import checks.FiniteLayerKernel
import checks.ProbePayments

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Joint Paper
variable {j : Side} {Q : Measure Record} {Z : Ω → Record} {f : ℝ → ℝ}
  {B : ℕ → ℕ}
open Growth.Sampling.Quadratic (markRegion jumpWindow jumpWindow_meas jumpWindow_full markRegion_box)

lemma Side.measurable_cutPayment (j : Side) (a : ℝ) (hf : Test f) (t : ℝ) (n : ℕ) :
    Measurable (j.cutPayment a f t n) :=
  raw_pay_meas (boundedField_known (field_known 0 t a j.field_pred hf.meas) t n).meas _

omit m in
lemma support_fits (hf : Test f) :
    ∀ᶠ n : ℕ in atTop, ∀ y, f y ≠ 0 → |y| ≤ (n:ℝ)+1 := by
  obtain ⟨r,hr⟩ := hf.2.isBounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn y hy
  rw [← Real.norm_eq_abs]
  exact (hr _ (subset_tsupport f hy)).trans (hn.trans (le_add_of_nonneg_right zero_le_one))

open Classical in
omit m in
/-- Once the spatial box contains the compact support the retained
integrand has precisely a bounded coefficient and marks in [1/N,N]. -/
theorem coefficient_formula (u : Density Ω) (hf : Test f) (a t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w (p : Mark), let N := (n:ℝ)+1
      let g := f p.2.1 * (u p.1 w p.2.1)^(1/a)
      boundedField (source a u f 0 t) t n w p =
        if p.1 ∈ Ioc 0 t ∧ p.2.2 ∈ Icc (1/N) N ∧ |g| ≤ N then g * p.2.2 else 0 := by
  filter_upwards [support_fits hf] with n hn w p
  dsimp only
  rw [boundedField_eq]
  by_cases ht : p.1 ∈ Ioc 0 t
  · by_cases hz : p.2.2 ∈ Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)
    · have hp : 0 < p.2.2 := lt_of_lt_of_le (by positivity) hz.1
      by_cases hy : f p.2.1 = 0
      · simp [source,shape,ht,hy]
      have hm : p ∈ markRegion t n := ⟨ht,abs_le.mp (hn _ hy),hz⟩
      simp only [hm,ht,hz,true_and,source,shape,ite_true,panel,Dynkin.root,
        abs_mul _ p.2.2,abs_of_pos hp,mul_le_mul_iff_left₀ hp]
    have hm : p ∉ markRegion t n := fun h => hz h.2.2
    rw [ite_eq_right (fun h => hm h.1),ite_eq_right (fun h => hz h.2.1)]
  have hm : p ∉ markRegion t n := fun h => ht h.1
  simp [hm,ht]

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.measurable_cutPayment
#print axioms StableHeat.Restart.support_fits
#print axioms StableHeat.Restart.coefficient_formula

