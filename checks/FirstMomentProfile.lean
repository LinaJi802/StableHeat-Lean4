import checks.IntegratedHeatInput
import checks.WeightedHolder

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands Jump
open Physical
variable (q : Jump.Tune)

def psiAt (X Y : SPDE.Path Ω) (τ h : ℝ) (w : Ω) :=
  ∫ x, |M h x (X τ w)-M h x (Y τ w)| ∂spatialWeight

def psiCost (P : Measure Ω) (X Y : SPDE.Path Ω) (τ h : ℝ) :=
  ∫ w, psiAt X Y τ h w ∂P

lemma psiCost_eq (P : Measure Ω) (X Y : SPDE.Path Ω) (τ h : ℝ) :
    psiCost P X Y τ h =
    ∫ w, (∫ x, SPDE.ψ x * |M h x (X τ w)-M h x (Y τ w)|) ∂P := by
  unfold psiCost psiAt
  apply integral_congr_ae
  filter_upwards with w
  rw [spatialWeight,integral_withDensity_eq_integral_toReal_smul ψ_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ψ_pos _).le,smul_eq_mul]

def firstMomentCap (a U : ℝ) := noiseConstant a *
  ((powerConstant a * (2*U)) ^ (1/a) * spatialWeight.real univ ^ (1-1/a))

theorem first_moment (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Budget P (psiAt X Y τ h) (firstMomentCap a (mass μ * reflectedArea a τ h)) := by
  have hf := mM (S := Ω × ℝ) (((hx.adapted τ hτ).mono (ℱ.le _) le_rfl).comp measurable_fst)
    (measurable_const (a := h)) measurable_snd
  have hg := mM (S := Ω × ℝ) (((hy.adapted τ hτ).mono (ℱ.le _) le_rfl).comp measurable_fst)
    (measurable_const (a := h)) measurable_snd
  have hm : Measurable (uncurry fun w x => |M h x (X τ w)-M h x (Y τ w)|) :=
    continuous_abs.measurable.comp (hf.sub hg)
  have he := (weighted_holder ha.1 (pulseCost_budget hx hy ha hτ hh)).scale
    (noiseConstant_pos ha.1).le
  rw [mul_assoc 2] at he
  exact reverse_budget hm (fun _ _ => abs_nonneg _) he (pulse_bound hx hy ha hτ hh)

end Details

end Manuscript

#print axioms Manuscript.Details.psiCost_eq
#print axioms Manuscript.Details.first_moment

