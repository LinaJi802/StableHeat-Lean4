import checks.RayCompensation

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

def radialCost (E : Geometric.Ground a) (u v : SPDE.Density Ω) (x s h : ℝ) (w : Ω) :=
  ENNReal.ofReal (h^(-1-ρ a (Lambda a))) *
    H E (rescale a h x (u s w)) (rescale a h x (v s w))

omit [IsProbabilityMeasure P] in
lemma radial_eq (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hh : 0 < h) (s x w) :
    radialCost E u v x s h w = physical E h x (u s w) (v s w) := by
  rw [change_variables ha hh E (hx.predictable.space s w) (hy.predictable.space s w)
    (hx.nonneg s w) (hy.nonneg s w),radialCost,← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),← rpow_neg_one,← rpow_add hh,sub_eq_add_neg]

theorem radial_integral (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x T : ℝ) :
    (∫⁻ w, ∫⁻ s in Ioc 0 T, radialCost E u v x s (T-s) w ∂volume ∂P) =
      ∫⁻ s in Ioc 0 T, average P E u v x s (T-s) := by
  let G (w : Ω) (s : ℝ) := physical E (T-s) x (u s w) (v s w)
  have hm : Measurable (Function.uncurry G) :=
    mphysical ha E (measurable_const.sub measurable_snd) measurable_const
      (mdensity hx.predictable measurable_snd measurable_fst)
      (mdensity hy.predictable measurable_snd measurable_fst)
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := P)
    (ν := volume.restrict (Ioc 0 T)) hm.aemeasurable)
  apply lintegral_congr
  intro w
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs =>
    radial_eq hx hy ha E (sub_pos.mpr hs.2) s x w

def firstValue (E : Geometric.Ground a) (μ η : State) (T x : ℝ) :=
  √(rayStart E T x μ * rayStart E T x η)

theorem first_inequality (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    (1/2:ℝ≥0∞) * (∫⁻ w, ∫⁻ s in Ioc 0 T, radialCost E u v x s (T-s) w ∂volume ∂P) ≤
      ENNReal.ofReal (firstValue E μ η T x) := by
  rw [radial_integral hx hy ha E x T,ray_compensation hx hy ha E x hT,← mul_assoc,
    ENNReal.div_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness),one_mul]
  exact zero_bound hx hy ha E x hT

end Details

end Manuscript

#print axioms Manuscript.Details.radial_eq
#print axioms Manuscript.Details.radial_integral
#print axioms Manuscript.Details.first_inequality

