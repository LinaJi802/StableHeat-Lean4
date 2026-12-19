import checks.RadialTonelli
import checks.ComparisonLoss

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

def weightedStart (θ : Measure ℝ) (E : Geometric.Ground a) (μ η : State) (τ T : ℝ) :=
  2 * ∫⁻ R in Ioc τ (T+1), ∫⁻ x, ENNReal.ofReal (firstValue E μ η R x) ∂θ

theorem tonelli_bound (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hτ : 0 < τ) (T : ℝ) :
    logIntegral θ P E u v τ T ≤ weightedStart θ E μ μ τ T := by
  let R h x := ∫⁻ s in Ioc τ T, average P E u v x s h
  have hm : Measurable (Function.uncurry R) :=
    (maverage_direct P ha E hx.predictable hy.predictable (measurable_snd.comp measurable_fst)
      measurable_snd (measurable_fst.comp measurable_fst)).lintegral_prod_right'
  have he : logIntegral θ P E u v τ T =
      ∫⁻ h in Ioc (0:ℝ) 1, ∫⁻ x, R h x ∂θ :=
    setLIntegral_congr_fun measurableSet_Ioc fun _ hh => I_eq_direct _ _ _ hx hy ha E hh.1
  have hv : Measurable (Function.uncurry (fun r x => ENNReal.ofReal (firstValue E μ μ r x))) :=
    (first_meas ha E μ μ).ennreal_ofReal
  rw [he,lintegral_lintegral_swap hm.aemeasurable,weightedStart,
    lintegral_lintegral_swap hv.aemeasurable,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  dsimp only [R]
  refine (rectangle hτ.le (f := average P E u v x)
    (maverage_direct P ha E hx.predictable hy.predictable measurable_const measurable_fst measurable_snd)).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  exact setLIntegral_mono' measurableSet_Ioc fun _ hr => sharpened_ray hx hy ha E x (hτ.trans hr.1)

def timePower (a τ T : ℝ) :=
  ∫⁻ r in Ioc τ (T+1), ENNReal.ofReal (r^(-Lambda a-1/2))

lemma time_finite (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T : ℝ) :
    timePower a τ T < ∞ := by
  let B := ENNReal.ofReal (τ^(-Lambda a-1/2))
  have hh : timePower a τ T ≤ ∫⁻ _ in Ioc τ (T+1), B := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
    exact rpow_le_rpow_of_nonpos hτ hr.1.le (by linarith only [time_pos ha])
  refine hh.trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem start_weight_bound (θ : Measure ℝ) [IsFiniteMeasure θ]
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hτ : 0 < τ) (T : ℝ) (μ : State)
    (hc : 0 < C) (hC : ∀ z, |G E z| ≤ C) :
    weightedStart θ E μ μ τ T ≤
      ENNReal.ofReal (2*C) * θ univ * ENNReal.ofReal (mass μ) * timePower a τ T := by
  have hp := mass_nn μ
  rw [weightedStart,timePower,← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  have ht := hτ.trans hr.1
  have h₁ := lintegral_mono (μ := θ) (f := fun x => ENNReal.ofReal (firstValue E μ μ r x))
    (g := fun _ => ENNReal.ofReal (C * r^(-Lambda a-1/2) * mass μ))
    (fun x => ENNReal.ofReal_le_ofReal (first_bound ha E hC ht x μ))
  rw [lintegral_const] at h₁
  refine (mul_le_mul' le_rfl h₁).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.tonelli_bound
#print axioms Manuscript.Details.time_finite
#print axioms Manuscript.Details.start_weight_bound
