import checks.TwoArrivals

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

/-- A deterministic counterpart of the almost-sure implication
`simultaneous_need`. Here path bounds are for the actual two replacements.
There is no common deterministic ceiling on the intermediate mass. -/
lemma required_on_paths (hs : 0 ≤ s) (hj : 1 ≤ j) (i : ℕ) (hx : succeeds H j x X)
    (hy₀ : succeeds H j y Y) (hc : Limited X) (hc' : Limited Y)
    (ho : ∀ r, Ordered (X r)) (ho' : ∀ r, Ordered (Y r))
    (hx₀ : X (min s (horizon j)) = u)
    (hr : s ≤ horizon j → ∀ t ≥ 0, X (s+t) = evolve a d u t w)
    (hr' : ∀ t ≥ 0, Y t = evolve a d v t w) :
    w ∈ necessary H a d x y s (horizon j) i u v := by
  have hp := H.duration i
  have ht := horizon_long hj
  have hm := (horizon_mem j).1
  have hy : succeeds H j y (walk a d v w) := (succeeds_congr hr').mp hy₀
  obtain ⟨C₁,h₁⟩ := hc
  obtain ⟨C₂,h₂⟩ := hc'
  obtain ⟨n,hn⟩ := exists_nat_gt (max C₁ C₂)
  have hK : max C₁ C₂ ≤ (levelUp H n).K :=
    hn.le.trans (le_add_of_nonneg_right zero_le_one)
  have hf : H.floor ≤ net (evolve a d v (horizon j) w) := by
    have hh := hy.1 _ (right_mem_Icc.mpr hm)
    rw [show grid j + horizon j = 1 by unfold horizon;ring,one_rpow,mul_one] at hh
    exact (floor_le H).trans hh
  refine mem_iUnion.mpr ⟨n,?_⟩
  unfold Target.need
  by_cases h : H.pause i ≤ s
  · rw [ite_eq_left (show (levelUp H n).pause i ≤ s from h)]
    have he := hx.1 (min s (horizon j)) ⟨le_min hs hm,min_le_right ..⟩
    rw [hx₀] at he
    have hh : H.pause i ≤ min s (horizon j) :=
      le_min h (hp.2.trans (le_trans (by norm_num) ht))
    exact ⟨(mul_le_mul_of_nonneg_left (rpow_le_rpow hp.1.le
      (hh.trans (le_add_of_nonneg_left (grid_pos j).le)) H.hβ.le) H.hz.le).trans he,hf⟩
  rw [ite_eq_right (show ¬(levelUp H n).pause i ≤ s from h)]
  have hd' := not_le.mp h
  specialize hr (by linarith only [ht,hp.2,hd'])
  have he := hx.1 (s+H.pause i) ⟨add_nonneg hs hp.1.le,by linarith only [ht,hp.2,hd']⟩
  rw [hr _ hp.1.le] at he
  have hh : H.pause i ≤ grid j+(s+H.pause i) := by linarith only [hs,grid_pos j]
  refine ⟨⟨?_,(mul_le_mul_of_nonneg_left (rpow_le_rpow hp.1.le hh H.hβ.le) H.hz.le).trans he⟩,hf⟩
  refine mem_iInter.mpr fun k l hl => ?_
  have hq := tick_mem (n := k) hp.1.le hl
  let τ := tick (H.pause i) k l
  have hspan : H.span i = 2*H.pause i := rfl
  have hx' := hx.2.2 i (s+τ) ⟨add_nonneg hs hq.1,
    by dsimp [τ];linarith only [hspan,hd',hq.2]⟩
  have hy' := hy₀.2.2 i τ ⟨hq.1,by dsimp [τ];linarith only [hspan,hq.1,hq.2]⟩
  have h₀ : s+τ ∈ Icc 0 1 :=
    ⟨add_nonneg hs hq.1,by dsimp [τ];linarith only [hd',hq.2,hp.2]⟩
  have h₀' : τ ∈ Icc 0 1 := ⟨hq.1,by dsimp [τ];linarith only [hq.2,hp.2]⟩
  erw [← hr τ hq.1,← hr' τ hq.1]
  exact ⟨inside_of_ball (grid_pos i) (ho _)
    ((h₁ _ h₀).trans ((le_max_left ..).trans hK)) hx',
    inside_of_ball (grid_pos i) (ho' _) ((h₂ _ h₀').trans ((le_max_right ..).trans hK)) hy'⟩

variable (h : TwoPaths a d μ U.j ω p q)
include h

theorem TwoPaths.required (hj : 1 ≤ U.j) (i : ℕ)
    (hp : hit U a d μ B K H c (mark a (mark a ω p) q) p)
    (hq : hit U a d μ B K H c (mark a (mark a ω p) q) q) :
    future a q.1 ω ∈ necessary H a d p.2.1 q.2.1 (q.1-p.1) (horizon U.j) i
      (stopped a d μ U.j p q ω) (laterSeed a d μ U.j ω p q) := by
  have hx := hp.2
  have hy := hq.2
  rw [branches,h.early] at hx
  rw [branches,h.late] at hy
  exact required_on_paths (sub_nonneg.mpr h.ht.le) hj i ((recorded_iff h.rp h.op).mp hx)
    ((recorded_iff h.rq h.oq).mp hy) h.bp h.bq h.op h.oq rfl h.runP h.runQ

lemma TwoPaths.later_bound (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hq : accepted U a d μ B K (mark a (mark a ω p) q) c q) :
    Ordered (laterSeed a d μ U.j ω p q) ∧
      net (laterSeed a d μ U.j ω p q) ≤ major a (relax U.H) * Selection.weight a U.j := by
  have hm : 0 < Selection.credit a d μ U.j (wipe q.1 (mark a (mark a ω p) q)) q :=
    hs.toConditions.gain_pos hc hq
  have hu := (hs.toConditions.gain hc hq).2.2
  rw [h.late] at hm
  rw [Rule.massAt,h.late] at hu
  rw [laterSeed,net_seed]
  exact ⟨(seed_couple hs.ha hs.hd.1 hm).order,hu⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.required_on_paths
#print axioms StableHeat.Cut.Concentration.TwoPaths.required
#print axioms StableHeat.Cut.Concentration.TwoPaths.later_bound

