import checks.StartUniform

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

def logIntegral (θ : Measure ℝ) (P : Measure Ω) (E : Geometric.Ground a)
    (u v : SPDE.Density Ω) (τ T : ℝ) :=
  ∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * Geometric.I θ P τ T E u v h

def siteCost (E : Geometric.Ground a) (u v : SPDE.Density Ω) (h : ℝ) (q : Site Ω) :=
  radialCost E u v q.1 q.2.1 h q.2.2

omit [IsProbabilityMeasure P] in
lemma site_meas (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    Measurable (Function.uncurry (siteCost E u v)) :=
  (measurable_fst.pow_const (-1-ρ a (Lambda a))).ennreal_ofReal.mul
    (mintegrand ha E hx.predictable hy.predictable)

lemma integrate_site (θ : Measure ℝ) [IsFiniteMeasure θ]
    {F : Site Ω → ℝ≥0∞} (hm : Measurable F) (P : Measure Ω) [IsProbabilityMeasure P] (τ T : ℝ) :
    (∫⁻ q, F q ∂zone θ P τ T) = ∫⁻ w, ∫⁻ x, ∫⁻ s in Ioc τ T, F (x,s,w) ∂volume ∂θ ∂P := by
  have hv : Measurable (fun p : ℝ × Ω => ∫⁻ s in Ioc τ T, F (p.1,s,p.2)) :=
    (hm.comp ((measurable_fst.fst).prodMk
      (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
  rw [zone,lintegral_prod _ hm.aemeasurable]
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := θ) (ν := P) (f := fun x w => ∫⁻ s in Ioc τ T, F (x,s,w)) hv.aemeasurable)
  refine lintegral_congr fun x => ?_
  exact lintegral_prod_symm (fun y => F (x,y)) (hm.comp (measurable_prodMk_left (x := x))).aemeasurable

theorem radial_tonelli (θ : Measure ℝ) [IsFiniteMeasure θ] (hx : SPDE.Solution N μ X u)
    (hy : SPDE.Solution N η Y v) (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (τ T : ℝ) :
    logIntegral θ P E u v τ T =
      ∫⁻ w, ∫⁻ x, ∫⁻ s in Ioc τ T, ∫⁻ h in Ioc (0:ℝ) 1,
        radialCost E u v x s h w ∂volume ∂volume ∂θ ∂P := by
  have hm := site_meas hx hy ha E
  have hh : logIntegral θ P E u v τ T =
      ∫⁻ h in Ioc (0:ℝ) 1, ∫⁻ y, siteCost E u v h y ∂zone θ P τ T ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro h hh
    dsimp only [Geometric.I]
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hh.1.le),
      ← rpow_neg_one,← rpow_add hh.1,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [siteCost,radialCost,Geometric.integrand,Geometric.profile,localDensity,sub_eq_add_neg]
  rw [hh,lintegral_lintegral_swap hm.aemeasurable]
  exact integrate_site θ hm.lintegral_prod_left' P τ T

end Details

end Manuscript

#print axioms Manuscript.Details.site_meas
#print axioms Manuscript.Details.integrate_site
#print axioms Manuscript.Details.radial_tonelli

