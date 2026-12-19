import checks.EnvelopeCap
import checks.QuotientDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The test φ = exp(-y²/4) + A F in Step 3 of Lemma 4.1. -/

lemma profile_data (ha : a ∈ Ioo (1:ℝ) 2) : Data (StableHeat.F a) :=
  ⟨Both.F_bb ha,fun y => ((spectral.1 a ha).positive y).le⟩

lemma guard_data (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) :
    Data (guardTest a C) :=
  bell_data.add ((profile_data ha).scale hc)

lemma guard_move (ha : a ∈ Ioo (1:ℝ) 2) (C y) :
    move a (guardTest a C) y =
      move a bell y + C * move a (StableHeat.F a) y := by
  have hf := (spectral.1 a ha).smooth
  have hb : ContDiff ℝ 2 bell := by unfold bell; fun_prop
  have h₀ := hf.differentiable (by norm_num)
  have h₁ := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have g₀ := hb.differentiable (by norm_num)
  have g₁ := (hb.deriv' (n := 1)).differentiable (by norm_num)
  have he : deriv (guardTest a C) =
      fun x => deriv bell x + C * deriv (StableHeat.F a) x := by
    funext x
    exact ((g₀ x).hasDerivAt.add ((h₀ x).hasDerivAt.const_mul C)).deriv
  have hd : deriv (fun x => deriv bell x + C * deriv (StableHeat.F a) x) y =
      deriv (deriv bell) y + C * deriv (deriv (StableHeat.F a)) y :=
    ((g₁ y).hasDerivAt.add ((h₁ y).hasDerivAt.const_mul C)).deriv
  simp only [move,gen,he,hd,guardTest]
  ring

lemma guard_killed (ha : a ∈ Ioo (1:ℝ) 2) (C y) :
    killed a (guardTest a C) y =
      (p a-1/4-y^2/8-a*damp a y)*bell y -
      C*((a-1)*damp a y*StableHeat.F a y) := by
  have hb : move a bell y = (p a-1/4-y^2/8)*bell y := by
    simpa only [one_mul] using bell_move a 1 y
  rw [killed,guard_move ha,hb,profile_move ha,guardTest,damp]
  ring

lemma guard_move_bb (ha : a ∈ Ioo (1:ℝ) 2) (C) : BB (move a (guardTest a C)) := by
  have hu : BB (move a (StableHeat.F a)) := by
    have he : move a (StableHeat.F a) = source a (StableHeat.F a) := by
      ext y
      rw [profile_move ha,damp,p_recip,← rpow_split ha.1 ((spectral.1 a ha).positive y).le]
      rfl
    rw [he]
    exact (power_data (profile_data ha) (zero_le_one.trans ha.1.le)).toBB
  have hb : BB (move a bell) := by simpa only [one_mul] using bell_move_bb a 1
  rw [show move a (guardTest a C) = _ from funext (guard_move ha C)]
  exact hb.add (hu.scale C)

lemma guard_upper (hd : Roof a D) (hc : 0 ≤ C) (y) :
    guardTest a C y ≤ (1+C*D)*bell y := by
  have hu : StableHeat.F a y ≤ D*bell y :=
    (hd.2 y).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [sq_nonneg y])) hd.1.le)
  rw [guardTest,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hc)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.guard_data
#print axioms StableHeat.Growth.Sampling.guard_killed
#print axioms StableHeat.Growth.Sampling.guard_move_bb
#print axioms StableHeat.Growth.Sampling.guard_upper

