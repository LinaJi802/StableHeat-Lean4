import checks.LinearTest

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


lemma bell_second (x : ℝ) : lap bell x = (x^2/4-1/2)*bell x := by
  have h : DifferentiableAt ℝ bell x := by unfold bell; fun_prop
  have he := (((hasDerivAt_id' x).div_const 2).neg.mul h.hasDerivAt).deriv
  unfold lap
  rw [bell_deriv]
  rw [show deriv (fun x => -(x/2)*bell x) x =
    -(1/2)*bell x + -(x/2)*deriv bell x from he,bell_deriv]
  ring

lemma bell_smooth : Smooth bell := by
  refine ⟨by unfold bell; fun_prop,3,by norm_num,fun x => ?_⟩
  have hp : 0 ≤ bell x := (exp_pos _).le
  have hu : bell x ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  have hv : |x| * bell x ≤ 5 := by
    have hw : |x| ≤ x^2+1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)])
    linarith [mul_le_mul_of_nonneg_right hw hp,bell_moment x]
  rw [bell_deriv,bell_second,abs_of_nonneg hp,abs_mul,abs_neg,abs_div,abs_of_nonneg hp,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨by linarith,by linarith,abs_le.mpr ?_⟩
  constructor <;> nlinarith [bell_moment x,mul_nonneg (sq_nonneg x) hp]

lemma smooth_zoom (hf : Smooth φ) (hr : 0 < r) (a x) :
    Smooth (zoom a r x φ) := by
  obtain ⟨B,hB,hb⟩ := hf.bounded
  let D := r^(-p a)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨?_,D*B + D*(B*(1/√r)) + D/r*B,by positivity,fun y => ?_⟩
  · unfold zoom coord
    have := hf.smooth
    fun_prop
  have h := hb (coord r x y)
  rw [lap,zoom_second hf.diff hf.diff' hr,space_zoom hf.diff]
  refine ⟨?_,?_,?_⟩
  · rw [zoom,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left h.1 hd).trans (by linarith [show 0 ≤ D*(B*(1/√r)) by positivity,show 0 ≤ D/r*B by positivity])
  · dsimp only
    rw [abs_mul,abs_of_nonneg hd,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/√r)]
    apply le_trans (b := D*(B*(1/√r)))
    · gcongr; exact h.2.1
    linarith [show 0 ≤ D*B by positivity,show 0 ≤ D/r*B by positivity]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ D/r by positivity)]
  exact (mul_le_mul_of_nonneg_left h.2.2 (by positivity : 0 ≤ D/r)).trans
    (le_add_of_nonneg_left (by positivity))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bell_second
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_smooth
#print axioms StableHeat.Growth.Sampling.Quadratic.smooth_zoom

