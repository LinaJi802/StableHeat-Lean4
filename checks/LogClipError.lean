import checks.LogAtFloor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {ε x y j k z : ℝ}

def logStep (ε x j : ℝ) := floorLog ε (x+j) - floorLog ε x

lemma logStep_eq (he : 0 < ε) (hx : ε ≤ x) (hr : 0 < r) (hh : x+j = x*r)
    (hl : ε ≤ x*r) : logStep ε x j = log r := by
  unfold logStep floorLog
  rw [hh,max_eq_right hx,max_eq_right hl,Real.log_mul (he.trans_le hx).ne' hr.ne']
  ring

lemma logStep_error (he : 0 < ε) (hx : 2*ε ≤ x) (hr : 0 < r) (hh : x+j = x*r) :
    (logStep ε x j)^2 ≤ (log r)^2 ∧ |logStep ε x j - log r| ≤ 2*(log r)^2 := by
  have hp : ε ≤ x := by linarith
  rcases le_or_gt ε (x*r) with hl|hl
  · rw [logStep_eq he hp hr hh hl,sub_self,abs_zero]
    exact ⟨le_rfl,by positivity⟩
  have h0 := he.trans_le hp
  have h₁ : r < 1/2 := (mul_lt_mul_iff_right₀ h0).mp (by linarith)
  have h₂ : log r ≤ -(1/2) := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
  have h₃ : log r ≤ logStep ε x j := by
    unfold logStep floorLog
    rw [hh,max_eq_right hp,max_eq_left hl.le,le_sub_iff_add_le,add_comm,
      ← Real.log_mul h0.ne' hr.ne']
    exact Real.log_le_log (mul_pos h0 hr) hl.le
  have h₄ : logStep ε x j ≤ 0 := by
    unfold logStep floorLog
    rw [hh,max_eq_right hp,max_eq_left hl.le]
    exact sub_nonpos.mpr (Real.log_le_log he hp)
  rw [abs_of_nonneg (sub_nonneg.mpr h₃)]
  constructor
  · nlinarith
  nlinarith

lemma one_log_step (he : 0 < ε) (hx : ε ≤ x) (hh : x+j = x*r) (u v : ℝ) :
    floorSlope ε x * ((u-1)*j) + u*(v - floorSlope ε x*j) = u*v-(r-1) := by
  have hp := he.trans_le hx
  rw [floorSlope,max_eq_right hx]
  field_simp
  linarith

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.logStep_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.logStep_error
#print axioms StableHeat.Growth.Sampling.Quadratic.one_log_step

