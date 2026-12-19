import checks.ScoreState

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

lemma omega_slope (hr : r < T+1) (x) :
    HasDerivAt (fun z => omega T z x)
      (1/2*Heat.P (T+1-r) (lap SPDE.ψ) x * (-1)) r := by
  exact (weight_smooth.heat_deriv (sub_pos.mpr hr) x).comp r
    ((hasDerivAt_id' r).const_sub (T+1))

lemma moving_derivatives (hs : s ≤ T) (ht : t < 1) (x) :
    deriv (fun z => omega T (z+t) x) s = deriv (fun z => omega T (s+z) x) t := by
  have h₁ := omega_slope (by linarith : s+t < T+1) x
  exact ((h₁.comp s ((hasDerivAt_id' s).add_const t)).deriv).trans
    ((h₁.comp t ((hasDerivAt_id' t).const_add s)).deriv.symm)

lemma ratio_slope (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Ioo (0:ℝ) 1) (x) :
    DCap (fun z => ratio T (s+z) x) t (unitCap T) := by
  have hr : s+t < T+1 := add_lt_add_of_le_of_lt hs.2 ht.2
  have h₁ := omega_slope hr x
  have h₂ := (h₁.comp t ((hasDerivAt_id' t).const_add s)).div_const (SPDE.ψ x)
  refine DCap.of_deriv h₂ ?_
  have he : |Heat.P (T+1-(s+t)) (lap SPDE.ψ) x| ≤ omega T (s+t) x := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (weight_smooth.bb.integral _ _)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact (curvature_bound _).2)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (ψ_pos x),abs_mul,abs_mul,abs_mul,abs_neg,
    abs_one,mul_one,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine le_trans ?_ (ratio_bound (show s+t ∈ Icc 0 (T+1) from
    ⟨add_nonneg hs.1 ht.1.le,hr.le⟩) x)
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans he) (ψ_pos x).le

end Details

end Manuscript

#print axioms Manuscript.Details.omega_slope
#print axioms Manuscript.Details.moving_derivatives
#print axioms Manuscript.Details.ratio_slope

