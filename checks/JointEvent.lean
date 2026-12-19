import checks.RemoveCeiling

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

lemma center_test (hr : 0 < r) (ho : Ordered u) (x) :
    centerMass x r u ≤ localTest (lens r x) u := by
  let D := (u.1 : Measure ℝ) - (u.2 : Measure ℝ)
  have he : localTest (lens r x) u = ∫ y, lens r x y ∂D :=
    difference_integral ho (lens_test hr x).smooth.bb
  rw [he,centerMass,← integral_indicator_one (show MeasurableSet (cell x r) from measurableSet_Icc)]
  refine integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Icc)
    (lens_test hr x).smooth.bb.integrable ?_
  intro y
  change (cell x r).indicator (1 : ℝ → ℝ) y ≤ lens r x y
  by_cases hy : y ∈ cell x r
  · rw [indicator_of_mem hy,Pi.one_apply,lens,cutoff_one (by positivity)]
    obtain ⟨hl,hu⟩ := hy
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  rw [indicator_of_notMem hy]
  exact cutoff_nn _ _

lemma inside_of_ball (hr : 0 < r) (ho : Ordered u) (h : net u ≤ K) (hb : insideBall x r u) :
    inside (lens r x) K u :=
  ⟨h,by linarith only [ho.nn,show 3 * net u / 4 ≤ _ from hb,center_test hr ho x]⟩

lemma floor_le (H : Target) : H.floor ≤ H.z :=
  mul_le_of_le_one_right H.hz.le (rpow_le_one (by norm_num) (by norm_num) H.hβ.le)

/-- The earlier comparison is read at the lesser of the elapsed time s
and its own horizon. If still running, it continues from u with the very
same future noise that drives the later pair v. -/
def simultaneous (H : Target) (j : ℕ) (a d x y s : ℝ) (u v : States) : Set World :=
  {w | (∃ X, succeeds H j x X ∧ X (min s (horizon j)) = u ∧
      (s ≤ horizon j → ∀ t ≥ 0, X (s+t) = evolve a d u t w)) ∧
    succeeds H j y (walk a d v w)}

lemma simultaneous_need (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hs : 0 ≤ s) (hj : 1 ≤ j)
    (H : Target) (x y i) :
    ∀ᵐ w ∂base a, w ∈ simultaneous H j a d x y s u v →
      w ∈ necessary H a d x y s (horizon j) i u v := by
  have hp := H.duration i
  have ht := horizon_long hj
  have hm := (horizon_mem j).1
  filter_upwards [bounded_net ha hd u (H.pause i),bounded_net ha hd v (H.pause i),
    hu.evolves ha hd,hv.evolves ha hd] with w hc hc' ho ho' hw
  obtain ⟨⟨X,hx,hx₀,hr⟩,hy⟩ := hw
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
  rw [hr τ hq.1] at hx'
  have hy' := hy.2.2 i τ ⟨hq.1,by dsimp [τ];linarith only [hspan,hq.1,hq.2]⟩
  exact ⟨inside_of_ball (grid_pos i) (ho τ)
    ((h₁ τ hq).trans ((le_max_left ..).trans hK)) hx',
    inside_of_ball (grid_pos i) (ho' τ) ((h₂ τ hq).trans ((le_max_right ..).trans hK)) hy'⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.center_test
#print axioms StableHeat.Cut.Concentration.simultaneous_need

