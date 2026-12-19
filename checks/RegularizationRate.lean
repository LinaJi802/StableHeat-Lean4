import checks.PartialDerivatives

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
variable {U : ℝ}
open Bands

lemma width_inverse (hU : 0 < U) : (q.σ U)⁻¹ = q.δ⁻¹ + q.L/U := by
  have hd := q.dp
  rw [Tune.σ,Tune.B,inv_div]
  field_simp
  exact add_comm _ _

lemma width_power (ha : a ∈ Ioo (1:ℝ) 2) (hU : 0 ≤ U) :
    q.σ U^(1-a)*U ≤ q.δ^(1-a)*U + q.L^(a-1)*U^(2-a) := by
  have hd := q.dp
  have hl := q.L_pos
  rcases hU.eq_or_lt with he|hp
  · subst U
    rw [mul_zero,mul_zero,zero_add]
    positivity
  have h := Real.rpow_add_le_add_rpow (inv_nonneg.mpr hd.le) (div_nonneg hl.le hp.le)
    (sub_nonneg.mpr ha.1.le) (by linarith [ha.2] : a-1 ≤ 1)
  rw [← width_inverse q hp,inv_rpow (q.σ_pos hp).le,← rpow_neg (q.σ_pos hp).le,
    inv_rpow hd.le,← rpow_neg hd.le,div_rpow hl.le hp.le,show -(a-1) = 1-a by ring] at h
  refine (mul_le_mul_of_nonneg_right h hp.le).trans_eq ?_
  rw [add_mul,show 2-a = 1-(a-1) by ring,rpow_sub hp 1 (a-1),rpow_one]
  ring

theorem regularized_rate (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    {f g : ℝ → ℝ} (hf : Slice f) (hg : Slice g) (x) :
    let U := A h x f g
    let c := 320*Both.cap a * h^((1-a)/2)
    Budget (Geometric.spatial a) (fun p => 5*toll q a h x f g p) (c*(q.σ U^(1-a)*U)) ∧
    c*(q.σ U^(1-a)*U) ≤ c*(q.δ^(1-a)*U + q.L^(a-1)*U^(2-a)) := by
  have hc := Both.cap_pos a
  constructor
  · exact ((toll_budget q ha hh hf hg x).scale (by norm_num : (0:ℝ) ≤ 5)).bigger
      (le_of_eq (by unfold heatPow; ring))
  exact mul_le_mul_of_nonneg_left (width_power q ha (A_nn hh hf.nn hg.nn x)) (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.width_inverse
#print axioms Manuscript.Details.width_power
#print axioms Manuscript.Details.regularized_rate

