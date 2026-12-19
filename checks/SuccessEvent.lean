import checks.SpatialRationalTimes

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

def horizon (j : ℕ) := 1-grid j
lemma horizon_mem (j) : horizon j ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (grid_le j),sub_le_self _ (grid_pos j).le⟩

lemma horizon_long (hj : 1 ≤ j) : 1/2 ≤ horizon j := by
  have h : grid j ≤ 1/2 := (grid_anti hj).trans_eq (by simp [grid])
  unfold horizon
  linarith only [h]

/-- The full uncountable-time requirements of (4.21), including the closed
spatial interval and the shifted lower curve. -/
def succeeds (H : Target) (j : ℕ) (x : ℝ) (X : ℝ → States) :=
  (∀ t ∈ Icc 0 (horizon j), H.z * (grid j + t)^H.β ≤ net (X t)) ∧
  net (X (horizon j)) ≤ H.K ∧
  ∀ i, ∀ t ∈ Icc 0 (H.span i), insideBall x (grid i) (X t)

/-- A countable test for this path property. -/
def recorded (H : Target) (j : ℕ) (x : ℝ) (X : ℝ → States) :=
  (∀ q, H.z * (grid j + checkTime 0 (horizon j) q)^H.β ≤
    net (X (checkTime 0 (horizon j) q))) ∧
  net (X (horizon j)) ≤ H.K ∧
  ∀ i q, covered x (grid i) (X (checkTime 0 (H.span i) q))

def success (H : Target) (j : ℕ) (a d x : ℝ) (u : States) :=
  {w | recorded H j x (walk a d u w)}

lemma recorded_iff (hc : regularPair X) (ho : ∀ t, Ordered (X t)) :
    recorded H j x X ↔ succeeds H j x X := by
  have ht := (horizon_mem j).1
  constructor
  · rintro ⟨hl,hk,he⟩
    refine ⟨?_,hk,fun i t hv => inside_by_rationals (he i) hc ho hv⟩
    intro t hv
    have hn := IsRightContinuous.continuous_comp hc net_cont
    have hm : Continuous fun v : ℝ => H.z * (grid j + max v 0)^H.β :=
      continuous_const.mul ((continuous_rpow_const H.hβ.le).comp (by fun_prop))
    exact sub_nonneg.mp (check_right
      (f := fun v => net (X v) - H.z * (grid j + v)^H.β) le_rfl hv
        (hn.sub hm.isRightContinuous) (fun q => sub_nonneg.mpr (hl q)))
  rintro ⟨hl,hk,he⟩
  exact ⟨fun q => hl _ (check_mem ht q),hk,fun i q =>
    (covered_iff (ho _)).mpr (he i _ (check_mem (H.range i).1 q))⟩

lemma walk_regular (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u) :
    ∀ᵐ w ∂base a, regularPair (walk a d u w) := by
  have hr := zero_lt_one.trans ha.1
  filter_upwards [good ha hd u.1, good ha hd u.2] with w h₁ h₂
  exact (h₁.cadlag hr hd.le).isRightContinuous.continuous_comp₂ (φ := Prod.mk)
    (h₂.cadlag hr hd.le).isRightContinuous continuous_id'

theorem event_ae (G : Couple a d u.1 u.2 m) (H : Target) (j x) :
    success H j a d x u =ᵐ[base a] {w | succeeds H j x (walk a d u w)} := by
  filter_upwards [walk_regular G.ha G.hd u,G.ordered] with w hr ho
  exact recorded_iff hr ho

lemma terminal (h : recorded H j x X) :
    net (X (horizon j)) ∈ Icc H.z H.K := by
  obtain ⟨q,hq⟩ := exists_rat_gt (horizon j)
  have hl := h.1 q
  rw [checkTime,min_eq_left (hq.le.trans (le_max_right _ _)),
    show grid j + horizon j = 1 by unfold horizon;ring,one_rpow,mul_one] at hl
  exact ⟨hl,h.2.1⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.recorded_iff
#print axioms StableHeat.Cut.Concentration.event_ae
#print axioms StableHeat.Cut.Concentration.terminal

