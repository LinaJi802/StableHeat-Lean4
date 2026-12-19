import checks.FixedHeatPower

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}

def staticInput (a h x C : ℝ) (u v : SPDE.Density Ω) : SPDE.Density Ω :=
  fun r w => C • Jump.plus a h x (u r w) (v r w)

lemma static_predictable (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v)
    (a h x C) : SPDE.Predictable ℱ (staticInput a h x C u v) := by
  let _ := SPDE.pred ℱ
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ => heatTest h x p.2) := by
    unfold heatTest Heat.K; fun_prop
  exact measurable_const.mul (hm.mul
    ((Measurable.pow_const hu (1/a)).add (Measurable.pow_const hv (1/a))))

lemma power_at (ha : 1 < a) (hh : 0 < h) (hc : 0 ≤ C) (hx : 0 ≤ b) (hy : 0 ≤ d) (x y) :
    |C*(heatTest h x y*(root a b+root a d))|^a ≤
      (C^a*2^a)*(heatTest h x y ^ a * (b+d)) := by
  have he := (Jump.heat_pos hh x y).le
  have hr := add_nonneg (root_nonneg a hx) (root_nonneg a hy)
  rw [abs_of_nonneg (mul_nonneg hc (mul_nonneg he hr)),
    mul_rpow hc (mul_nonneg he hr),mul_rpow he hr]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (plus_le ha hx hy) (rpow_nonneg he _)) (rpow_nonneg hc _)).trans
  exact le_of_eq (by ring)

lemma static_input (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : 1 < a) (hT : 0 ≤ T) (hh : 0 < h) (x) (hc : 0 ≤ C) :
    inputPower P a T (staticInput a h x C u v) < ∞ := by
  have he := (static_budget hx hy (zero_lt_one.trans ha) hT hh x).scale
    (mul_nonneg (rpow_nonneg hc a) (rpow_nonneg zero_le_two a))
  have up := he.cap
  have hm : Measurable (fun w => C^a*2^a*staticRay a h x u v w) := (measurable_const (a := C^a*2^a)).mul
    (static_meas hx.predictable hy.predictable a h x)
  rw [slab,lintegral_prod _ hm.ennreal_ofReal.aemeasurable,SPDE.clock,
    lintegral_prod _ hm.ennreal_ofReal.lintegral_prod_right'.aemeasurable] at up
  refine lt_of_le_of_lt (lintegral_mono fun w => lintegral_mono fun r =>
    lintegral_mono fun y => ?_) (up.trans_lt ENNReal.ofReal_lt_top)
  exact ENNReal.ofReal_le_ofReal
    (power_at ha hh hc (hx.nonneg _ _ _) (hy.nonneg _ _ _) _ _)

end Details

end Manuscript

#print axioms Manuscript.Details.static_predictable
#print axioms Manuscript.Details.power_at
#print axioms Manuscript.Details.static_input

