import checks.TonelliBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid
variable {τ C : ℝ}

lemma weight_total :
    spatialWeight univ = ENNReal.ofReal (∫ x, ‖SPDE.ψ x‖) := by
  rw [spatialWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ψ_int (ae_of_all _ fun x => (ψ_pos x).le)]
  simp only [Real.norm_of_nonneg (ψ_pos _).le]

lemma log_expansion (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (τ T : ℝ) :
    logIntegral spatialWeight P E u v τ T =
      ∫⁻ w, ∫⁻ x, ENNReal.ofReal (SPDE.ψ x) *
        (∫⁻ s in Ioc τ T, ∫⁻ h in Ioc (0:ℝ) 1, radialCost E u v x s h w) ∂volume ∂P := by
  rw [radial_tonelli spatialWeight hx hy ha E τ T]
  apply lintegral_congr
  intro w
  have hh : Measurable (fun y => ∫⁻ h in Ioc (0:ℝ) 1, siteCost E u v h y) :=
    (site_meas hx hy ha E).lintegral_prod_left'
  exact weighted_lintegral (hh.comp (measurable_fst.prodMk
    (measurable_snd.prodMk (measurable_const (a := w))))).lintegral_prod_right'

lemma start_expansion (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (μ η : State) (τ T : ℝ) :
    weightedStart spatialWeight E μ η τ T =
      2 * ∫⁻ R in Ioc τ (T+1), ∫⁻ x, ENNReal.ofReal (SPDE.ψ x) *
        ENNReal.ofReal (firstValue E μ η R x) := by
  unfold weightedStart
  congr 1
  exact lintegral_congr fun R =>
    weighted_lintegral ((first_meas ha E μ η).comp
      (measurable_prodMk_left (x := R))).ennreal_ofReal

theorem log_chain (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    ∃ C > (0:ℝ), ∀ τ > 0, ∀ T,
      let b := ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖SPDE.ψ x‖) *
        ENNReal.ofReal (mass μ) * timePower a τ T
      logIntegral spatialWeight P E u v τ T ≤ weightedStart spatialWeight E μ μ τ T ∧
      weightedStart spatialWeight E μ μ τ T ≤ b ∧ b < ∞ := by
  obtain ⟨C,hC,h⟩ := G_bound E
  refine ⟨2*C,by positivity,fun τ hτ T => ?_⟩
  have he := start_weight_bound spatialWeight ha E hτ T μ hC h
  rw [weight_total] at he
  exact ⟨tonelli_bound spatialWeight hx hy ha E hτ T,he,ENNReal.mul_lt_top
    (by finiteness) (time_finite ha hτ T)⟩

/-- Lemma 2.8 obtained via the jump martingale and its exact compensation. -/
theorem geometric_from_jumps (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hτ : 0 < τ) (T : ℝ) :
    (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * Geometric.I spatialWeight P τ T E u v h) < ⊤ := by
  obtain ⟨_,_,h⟩ := log_chain hx hy ha E
  obtain ⟨h₁,h₂,h₃⟩ := h τ hτ T
  exact (h₁.trans h₂).trans_lt h₃

end Details

end Manuscript

#print axioms Manuscript.Details.weight_total
#print axioms Manuscript.Details.log_expansion
#print axioms Manuscript.Details.start_expansion
#print axioms Manuscript.Details.log_chain
#print axioms Manuscript.Details.geometric_from_jumps

