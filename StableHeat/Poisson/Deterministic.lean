import StableHeat.Poisson.Noise

/-! Centering and transforming deterministic Poisson integrals. -/
noncomputable section
namespace StableHeat.Poisson
open MeasureTheory Set Filter Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {f : Mark → ℝ} (N : Noise a P ℱ)

namespace Noise
def step (f : Mark → ℝ) := compensated a N.N f
lemma step_meas (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f) :
    Measurable[ℱ t] (N.step f) :=
  (N.adapted hs hst h).sub measurable_const

lemma step_scale (c : ℝ) (ω : Ω) :
    N.step (fun x => c*f x) ω = c*N.step f ω := by
  simp only [step,compensated,raw,integral_const_mul,mul_sub]

lemma step_laplace (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, exp (-N.step f ω) ∂P) =
      P.real A * exp (∫ p, κ (f p) ∂intensity a) := by
  have hg := (h.comp (g := fun x => exp (-x)-1) (by fun_prop) (by simp)).integrable
  simp only [step,compensated,neg_sub]
  simp only [sub_eq_add_neg,exp_add]
  rw [integral_const_mul,N.law hs hst h A hA]
  unfold κ
  rw [integral_add hg h.integrable,exp_add]
  ring

variable [IsProbabilityMeasure P]

lemma step_exp (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f) :
    Integrable (fun ω => exp (-N.step f ω)) P := by
  apply Integrable.of_integral_ne_zero
  have e := N.step_laplace hs hst h (MeasurableSet.univ : MeasurableSet[ℱ s] univ)
  rw [setIntegral_univ,probReal_univ,one_mul] at e
  rw [e]
  exact (exp_pos _).ne'

lemma step_integrable (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f) :
    Integrable (N.step f) P := by
  have hm : Measurable (N.step f) := (N.step_meas hs hst h).mono (ℱ.le _) le_rfl
  apply ((N.step_exp hs hst h).add (N.step_exp hs hst (h.mul (-1)))).mono'
    hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs,Pi.add_apply,step_scale,neg_one_mul,neg_neg]
  exact abs_le.mpr ⟨by linarith [add_one_le_exp (-N.step f ω),exp_pos (N.step f ω)],
    by linarith [add_one_le_exp (N.step f ω),exp_pos (-N.step f ω)]⟩

lemma step_centered (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, N.step f ω ∂P) = 0 := by
  have hc := integrable_const (μ := P) (∫ p, f p ∂intensity a)
  have hr : Integrable (raw N.N f) P := by
    simpa only [step,compensated,Pi.add_def,sub_add_cancel] using!
      (N.step_integrable hs hst h).add hc
  unfold step compensated
  rw [integral_sub hr.integrableOn hc.integrableOn,
    N.mean hs hst h A hA,setIntegral_const,smul_eq_mul,sub_self]

end Noise
end StableHeat.Poisson
