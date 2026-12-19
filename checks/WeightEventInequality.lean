import checks.ConditionalAbsoluteRise
import StableHeat.Chain.Center

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma multiply_on_past (hm : Measurable[ℱ s] X) (hn : ∀ w, 0 ≤ X w)
    (hu : Integrable U P) (hv : Integrable V P)
    (hx : Integrable (X*U) P) (hy : Integrable (X*V) P)
    (he : ∀ E, MeasurableSet[ℱ s] E → (∫ w in E, U w ∂P) ≤ ∫ w in E, V w ∂P) :
    (∫ w, X w * U w ∂P) ≤ ∫ w, X w * V w ∂P := by
  have ha : P[U | ℱ s] ≤ᵐ[P] P[V | ℱ s] := by
    apply Growth.past_le stronglyMeasurable_condExp.measurable
      stronglyMeasurable_condExp.measurable integrable_condExp integrable_condExp
    intro E hE
    rw [setIntegral_condExp (ℱ.le s) hu hE,setIntegral_condExp (ℱ.le s) hv hE]
    exact he E hE
  change (∫ w, (X * U) w ∂P) ≤ ∫ w, (X * V) w ∂P
  rw [← integral_condExp (ℱ.le s),← integral_condExp (ℱ.le s) (f := X * V)]
  refine integral_mono_ae integrable_condExp integrable_condExp ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hx hu,
    condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hy hv,ha] with w h₁ h₂ h
  rw [h₁,h₂,Pi.mul_apply,Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left h (hn w)

lemma pay_exception (hm : Measurable[ℱ s] X) (hn : ∀ w, 0 ≤ X w)
    (hx : Integrable X P) (hb : MeasurableSet B) (hy : Integrable Y P)
    (hi : Integrable (X*Y) P)
    (he : ∀ E, MeasurableSet[ℱ s] E → c * (P.real E - P.real (E ∩ B)) ≤ ∫ w in E, Y w ∂P) :
    c * ((∫ w, X w ∂P) - ∫ w in B, X w ∂P) ≤ ∫ w, X w * Y w ∂P := by
  let U := fun w : Ω => c - B.indicator (fun _ => c) w
  have hu : Integrable U P := (integrable_const c).sub ((integrable_const _).indicator hb)
  have h (w : Ω) : X w * U w = c * (X w - B.indicator X w) := by
    by_cases hw : w ∈ B
    · simp [U,hw]
    simp [U,hw,mul_comm]
  have hh : Integrable (X*U) P := by
    exact ((hx.sub (hx.indicator hb)).const_mul c).congr (ae_of_all _ fun w => (h w).symm)
  refine le_trans (le_of_eq ?_) (multiply_on_past hm hn hu hy hh hi ?_)
  · simp_rw [h]
    rw [integral_const_mul,integral_sub hx (hx.indicator hb),integral_indicator hb]
  intro E hE
  refine le_trans (le_of_eq ?_) (he E hE)
  unfold U
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hb),
    setIntegral_const,setIntegral_indicator hb,setIntegral_const,smul_eq_mul,smul_eq_mul]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.multiply_on_past
#print axioms Manuscript.Mesh.pay_exception

