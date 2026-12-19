import checks.GuardProfile

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A uniform, strictly negative drift coefficient on the chosen
test. The inner region uses the positive pointwise lower bound on F and
the exterior uses the quadratic term of the Gaussian generator. -/

lemma central_min (ha : a ∈ Ioo (1:ℝ) 2) (hy : y^2 ≤ 16) :
    (γ a)^p a * exp (-8) ≤ StableHeat.F a y := by
  have hg := gamma_pos ha
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hy] : (-8:ℝ) ≤ -(y^2)/2))
    (by positivity)) ((spectral.1 a ha).lower_bound y)

lemma guard_drop (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∃ A > 0, ∀ y, killed a (guardTest a A) y ≤ -(1/4)*bell y := by
  have hg := gamma_pos ha
  let m := (γ a)^p a * exp (-8)
  let d := m^(1/p a)
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 < d := by unfold d; positivity
  have ha' := sub_pos.mpr ha.1
  let A := 2 / ((a-1)*d*m)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,fun y => ?_⟩
  have hb : 0 < bell y := exp_pos _
  have hF := (spectral.1 a ha).positive y
  have hg' : 0 < damp a y := by unfold damp; positivity
  have hk := mul_nonneg (mul_nonneg (zero_le_one.trans ha.1.le) hg'.le) hb.le
  rw [guard_killed ha]
  rcases le_total (y^2) 16 with hy|hy
  · have hu : m ≤ StableHeat.F a y := central_min ha hy
    have hl : d ≤ damp a y := rpow_le_rpow hm.le hu
      (by have := one_lt_p ha; positivity)
    have hv : 2 ≤ A*((a-1)*damp a y*StableHeat.F a y) := by
      conv_lhs => rw [← div_mul_cancel₀ 2 (by positivity : (a-1)*d*m ≠ 0)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hl ha'.le) hu hm.le (by positivity)) hA.le
    have hbell : bell y ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg y])
    linarith only [hk,hv,hbell,mul_le_mul_of_nonneg_right hp.le hb.le,
      mul_nonneg (sq_nonneg y) hb.le]
  have ht : 0 ≤ A*((a-1)*damp a y*StableHeat.F a y) := by positivity
  linarith only [ht,hk,mul_le_mul_of_nonneg_right hy hb.le,
    mul_le_mul_of_nonneg_right hp.le hb.le,hb]

theorem strictly_killed (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∃ A > 0, ∃ c > 0, ∀ y, killed a (guardTest a A) y ≤ -c*guardTest a A y := by
  obtain ⟨A,hA,h⟩ := guard_drop ha hp
  obtain ⟨D,hd⟩ := roof ha
  have h₁ := hd.1
  let c := 1/(4*(1+A*D))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨A,hA,c,hc,fun y => (h y).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonpos_left (guard_upper hd hA.le y)
    (neg_nonpos.mpr hc.le))
  unfold c
  exact le_of_eq (by field_simp)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.guard_drop
#print axioms StableHeat.Growth.Sampling.strictly_killed

