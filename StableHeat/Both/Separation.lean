import StableHeat.Geometric.Formula

/-! Two exponentials with different rates, multiplied by nonnegative
affine functions, cannot agree at all three equally spaced points.
This finite-difference argument avoids analytic continuation. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE.Dynkin
variable {a x y u v c d : ℝ}

def wave (x c u r : ℝ) := exp (-r*x/2)*√(c+u*r)

lemma wave_square (x : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) {r} (hr : 0 ≤ r) :
    wave x c u r ^ 2 = exp (-r*x)*(c+u*r) := by
  rw [wave,mul_pow,sq_sqrt (by positivity),pow_two,← exp_add,add_halves]

lemma coincide (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) {r} (hr : 0 ≤ r)
    (h : wave x c u r = wave y c v r) :
    c+u*r = exp (r*(x-y))*(c+v*r) := by
  have he := congrArg (·^2) h
  rw [wave_square _ hc hu hr,wave_square _ hc hv hr] at he
  apply mul_left_cancel₀ (exp_pos (-r*x)).ne'
  rw [he,← mul_assoc,← exp_add,show -r*x+r*(x-y) = -r*y by ring]

lemma different (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : c+u+v = 1)
    (hx : y < x) : ∃ r ∈ Icc (1:ℝ) 2, wave x c u r ≠ wave y c v r := by
  by_contra! he
  let E := exp ((x-y)/2)
  have hp : 1 < E := one_lt_exp_iff.mpr (half_pos (sub_pos.mpr hx))
  have h₁ := coincide hc hu hv (by norm_num) (he 1 (by norm_num))
  have h₂ := coincide hc hu hv (by norm_num) (he (3/2) (by norm_num))
  have h₃ := coincide hc hu hv (by norm_num) (he 2 (by norm_num))
  rw [one_mul,mul_one,mul_one] at h₁
  have hcv : 0 < c+v := by
    by_contra! ht
    have hz : c+v = 0 := by linarith
    rw [hz,mul_zero] at h₁
    linarith
  rw [show (3:ℝ)/2*(x-y) = x-y+(x-y)/2 by ring,exp_add] at h₂
  rw [show 2*(x-y) = x-y+((x-y)/2+(x-y)/2) by ring,exp_add,exp_add] at h₃
  have hl : 0 < exp (x-y) * ((c+v)*(E-1)^2 + v*E*(E-1)) :=
    mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg (mul_pos hcv
      (sq_pos_of_pos (sub_pos.mpr hp))) (mul_nonneg (mul_nonneg hv
        (zero_le_one.trans hp.le)) (sub_nonneg.mpr hp.le)))
  unfold E at hl
  linarith only [hl,h₁,h₂,h₃]

lemma separate (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : c+u+v = 1)
    (hx : x ≠ y) :
    0 < ∫ r in (1:ℝ)..2, (wave x c u r-wave y c v r)^2 := by
  refine intervalIntegral.integral_pos (by norm_num)
    (show Continuous (fun r => (wave x c u r-wave y c v r)^2) by unfold wave; fun_prop).continuousOn
    (fun _ _ => sq_nonneg _) ?_
  rcases lt_or_gt_of_ne hx with hxy|hxy
  · obtain ⟨r,hr,he⟩ := different hc hv hu (by linarith) hxy
    exact ⟨r,hr,sq_pos_of_ne_zero (sub_ne_zero.mpr he.symm)⟩
  · obtain ⟨r,hr,he⟩ := different hc hu hv h hxy
    exact ⟨r,hr,sq_pos_of_ne_zero (sub_ne_zero.mpr he)⟩

end StableHeat.Both
