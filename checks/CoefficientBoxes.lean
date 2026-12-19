import checks.MarkRegions
import checks.OrdinaryConvergence

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

open Growth.Sampling.Quadratic (markRegion jumpWindow jumpWindow_meas jumpWindow_full markRegion_box)

/-- If F = g*z, retain the coefficient when |g| ≤ n+1 and restrict
the jump size to [1/(n+1),n+1]. Also restrict |y| to n+1. -/
def boundedField (F : Poisson.Field Ω) (t : ℝ) (n : ℕ) : Poisson.Field Ω :=
  withinBox (fun w p => if |F w p| ≤ ((n:ℝ)+1)*p.2.2 then F w p else 0) (markRegion t n)

open Classical in
omit m in
lemma boundedField_eq (F : Poisson.Field Ω) (t : ℝ) (n : ℕ) (w : Ω) (p : Mark) :
    boundedField F t n w p =
      if p ∈ markRegion t n ∧ |F w p| ≤ ((n:ℝ)+1)*p.2.2 then F w p else 0 := by
  by_cases hp : p ∈ markRegion t n <;> simp [boundedField,withinBox,uncurry,hp]

omit m in
lemma boundedField_cap (F : Poisson.Field Ω) (t : ℝ) (n : ℕ) (w : Ω) (p : Mark) :
    |boundedField F t n w p| ≤ ((n:ℝ)+1)^2 ∧ toll (boundedField F t n w p) ≤ toll (F w p) := by
  rw [boundedField_eq]
  split
  · rename_i h
    exact ⟨h.2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h.1.2.2.2 (by positivity)),le_rfl⟩
  simp only [toll,abs_zero,κ_zero]
  exact ⟨sq_nonneg _,κ_nn _⟩

omit m in
lemma boundedField_time (F : Poisson.Field Ω) (t : ℝ) (n : ℕ) (w : Ω) (p : Mark)
    (hp : p.1 ∉ Ioc 0 t) : boundedField F t n w p = 0 := by
  rw [boundedField_eq,ite_eq_right (fun h => hp h.1.1)]

lemma boundedField_known (h : Known ℱ F) (t : ℝ) (n : ℕ) : Known ℱ (boundedField F t n) := by
  refine Known.withinBox ?_ (measurableSet_Ioc.prod (jumpWindow_meas n))
  let _ := predict ℱ
  have hm : Measurable (uncurry F) := h
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm)
    (measurable_const.mul (predict_mark ℱ).snd.snd)) hm measurable_const

lemma boundedField_int [IsProbabilityMeasure P] (h : Known ℱ F) (ha : a ∈ Ioo (1:ℝ) 2)
    (t : ℝ) (n : ℕ) : Integrable (uncurry (boundedField F t n)) (P.prod (intensity a)) := by
  let A := (univ ×ˢ markRegion t n : Set (Ω × Mark))
  have hm : MeasurableSet A := MeasurableSet.univ.prod (markRegion_box ha t n).measurable
  have hv : (P.prod (intensity a)) A < ⊤ := by
    rw [show A = _ ×ˢ _ from rfl,Measure.prod_prod,measure_univ,one_mul]
    exact (markRegion_box ha t n).finite
  have hi : IntegrableOn (uncurry (boundedField F t n)) A (P.prod (intensity a)) :=
    IntegrableOn.of_bound hv (boundedField_known h t n).meas.aestronglyMeasurable
      (((n:ℝ)+1)^2) (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs]
        exact (boundedField_cap F t n q.1 q.2).1)
  apply (hi.integrable_indicator hm).congr
  refine ae_of_all _ fun q => ?_
  by_cases hq : q.2 ∈ markRegion t n <;> simp [A,uncurry,boundedField_eq,hq]

end StableHeat.Restart

#print axioms StableHeat.Restart.boundedField_cap
#print axioms StableHeat.Restart.boundedField_time
#print axioms StableHeat.Restart.boundedField_known
#print axioms StableHeat.Restart.boundedField_int

