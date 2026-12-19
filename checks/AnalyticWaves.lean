import checks.LevyInterval
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

def affineExp (x c d r : ℝ) := exp (-r*x)*(c+d*r)

lemma affine_analytic (x c d) : AnalyticOnNhd ℝ (affineExp x c d) univ := by
  intro r _
  exact ((analyticAt_id.neg.mul analyticAt_const).rexp).mul
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

lemma extend_affine (he : EqOn (affineExp x c d) (affineExp y c e) (Icc (1:ℝ) 2)) :
    affineExp x c d = affineExp y c e := by
  refine (affine_analytic x c d).eq_of_eventuallyEq (affine_analytic y c e)
    (z₀ := 3/2) ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (1:ℝ) < 3/2) (by norm_num : (3/2:ℝ) < 2)]
    with r hr
  exact he hr

lemma affine_decay (hk : 0 < k) (c d : ℝ) :
    Tendsto (affineExp k c d) atTop (𝓝 0) := by
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk).const_mul c
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk).const_mul d
  have hu := h₀.add h₁
  simp only [mul_zero,zero_add,rpow_zero,rpow_one,one_mul] at hu
  refine hu.congr' (.of_forall fun r => ?_)
  dsimp only [affineExp]
  rw [show -r*k = -k*r by ring]
  ring

lemma no_agreement (hx : y < x) (hc : 0 ≤ c) (he : 0 ≤ e) (hs : c+d+e = 1)
    (h : EqOn (affineExp x c d) (affineExp y c e) (Icc (1:ℝ) 2)) : False := by
  have ht := extend_affine h
  have hr (r) : affineExp (x-y) c d r = c+e*r := by
    apply mul_left_cancel₀ (exp_pos (-r*y)).ne'
    rw [affineExp,← mul_assoc,← exp_add,show -r*y + -r*(x-y) = -r*x by ring]
    exact congrFun ht r
  have hl : c+e ≤ 0 := by
    refine ge_of_tendsto (affine_decay (sub_pos.mpr hx) c d) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r h₁
    rw [hr]
    exact add_le_add le_rfl (le_mul_of_one_le_right he h₁)
  have h₁ := hr 1
  have hu : c+e = 0 := le_antisymm hl (add_nonneg hc he)
  rw [mul_one,hu,affineExp,mul_eq_zero] at h₁
  exact (show c+d*1 ≠ 0 by linarith).elim (h₁.resolve_left (exp_pos _).ne')

end Details

end Manuscript

#print axioms Manuscript.Details.affine_analytic
#print axioms Manuscript.Details.extend_affine
#print axioms Manuscript.Details.affine_decay
#print axioms Manuscript.Details.no_agreement

