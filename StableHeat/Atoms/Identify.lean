import StableHeat.Atoms.Local
import StableHeat.Restart.Atom

/-! Countably many deterministic smooth tests identify all the jumps
of the measure-valued process at once, including at random times. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology SPDE Poisson Joint
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t d : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {f : ℝ → ℝ} {I : ℝ → Ω → ℝ} {w : Ω} {p : Mark} [IsProbabilityMeasure P]

open Heat
open scoped ContDiff in
omit [IsProbabilityMeasure P] in
lemma identify_simultaneously {ι : Type*} {U V : Ω → ι → State} {R : Ω → ι → Prop}
    (h : ∀ f, Test f → ∀ᵐ w ∂P, ∀ i, R w i → eval (U w i) f = eval (V w i) f) :
    ∀ᵐ w ∂P, ∀ i, R w i → U w i = V w i := by
  suffices he : ∀ᵐ w ∂P, ∀ n : ℕ, ∀ x : ℚ, ∀ i, R w i →
      M (mesh n) x (U w i) = M (mesh n) x (V w i) from
    he.mono fun _ hw i hi => Joint.identify fun n x => hw n x i hi
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ?_
  let f := fun k : ℕ => cutoff ((k:ℝ)+1) * heatTest (mesh n) x
  have hf (k : ℕ) : Test (f k) := by
    have hc := cutoff_test (R := (k:ℝ)+1) (by positivity)
    have hm : ContDiff ℝ ∞ (heatTest (mesh n) x) := by
      unfold heatTest K
      fun_prop
    exact ⟨hc.1.mul hm,hc.2.mul_right⟩
  have hl (ρ : State) : Tendsto (fun k => eval ρ (f k)) atTop (𝓝 (M (mesh n) x ρ)) := by
    obtain ⟨C,hC⟩ := (K_bb (mesh_pos n) x).bound
    refine eval_limit ρ (fun k => (hf k).meas) (B := C) (fun k y => ?_) (fun y => ?_)
    · rw [show f k y = _ * _ from Pi.mul_apply _ _ _,abs_mul,abs_of_nonneg (cutoff_nn _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le _ _)).trans (hC y)
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)]
        with k hk
      simp only [f,Pi.mul_apply,cutoff_one (R := (k:ℝ)+1) (by positivity)
        (show |y| ≤ (k:ℝ)+1 by linarith),one_mul]
  filter_upwards [ae_all_iff.mpr (fun k => h (f k) (hf k))] with w hw i hi
  exact tendsto_nhds_unique_of_eventuallyEq (hl (U w i)) (hl (V w i))
    (Eventually.of_forall fun k => hw k i hi)

theorem WeakSolution.at_atom (h : WeakSolution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ p : Mark, N.N w {p} ≠ 0 →
      X p.1 w = Cut.place (prior X w p.1) p.2.1 (u p.1 w p.2.1 ^ (1/a)*p.2.2) := by
  apply identify_simultaneously (R := fun w p => N.N w {p} ≠ 0)
    (U := fun w p => X p.1 w) (V := fun w p =>
      Cut.place (prior X w p.1) p.2.1 (u p.1 w p.2.1 ^ (1/a)*p.2.2))
  intro f hf
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hb : BB f := ⟨hf.meas,C,fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  filter_upwards [h.jumps ha hf,N.simple_marks] with w hw hs p hp
  obtain ⟨ht,hz⟩ := (hs.atom hp).1
  have hn := mul_nonneg (rpow_nonneg (h.nonneg p.1 w p.2.1) (1/a)) hz.le
  have he := hw p.1 ht
  rw [hs.level_eq hp,integral_dirac,atMark] at he
  rw [Cut.place_eval _ _ hn hb]
  linarith only [he]

theorem WeakSolution.off_atoms (h : WeakSolution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ t > 0, (∀ p : Mark, p.1 = t → N.N w {p} = 0) → X t w = prior X w t := by
  have hh : ∀ᵐ w ∂P, ∀ t, (0 < t ∧ ∀ p : Mark, p.1 = t → N.N w {p} = 0) →
      X t w = prior X w t := by
    apply identify_simultaneously (R := fun w t =>
      0 < t ∧ ∀ p : Mark, p.1 = t → N.N w {p} = 0)
      (U := fun w t => X t w) (V := prior X)
    intro f hf
    filter_upwards [h.jumps ha hf,N.simple_marks] with w hw hs t ht
    have he := hw t ht.1
    rw [Measure.restrict_eq_zero.mpr (hs.empty ht.2),integral_zero_measure] at he
    exact sub_eq_zero.mp he
  exact hh.mono fun _ hw t ht he => hw t ⟨ht,he⟩

end StableHeat.Paper
