import checks.UniformFirstDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

lemma point_second_derivative (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    deriv (deriv (StableHeat.F a)) x =
      2 * StableHeat.F a x ^ a - 2 * p a * StableHeat.F a x - x * deriv (StableHeat.F a) x := by
  rw [F_eq ha]
  let P := canonical a ha
  rw [show deriv P.F = P.D from funext fun t => (P.dF t).deriv,(P.ode x).deriv]

lemma second_joint (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (uncurry (fun b => deriv (deriv (StableHeat.F b)))) (a,x) := by
  have hf := actual_F_joint ha x
  have hd := first_joint ha x
  have h₂ : ContinuousAt (fun _ : ℝ × ℝ => (2:ℝ)) (a,x) := continuousAt_const
  have h₁ := hf.rpow continuousAt_fst (.inl (actual_positive ha x).ne')
  have he := ((h₂.mul h₁).sub ((h₂.mul (source_exponent_p ha x)).mul hf)).sub
    (continuousAt_snd.mul hd)
  apply he.congr
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ha)] with z hz
  exact (point_second_derivative hz z.2).symm

/-- Local C² continuity in the exponent and continuity of the
potential in the sup norm at each exponent a. -/
theorem profile_C2_loc (ha : a ∈ Ioo (1:ℝ) 2) {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn StableHeat.F (StableHeat.F a) (𝓝 a) S ∧
    TendstoUniformlyOn (fun b => deriv (StableHeat.F b)) (deriv (StableHeat.F a)) (𝓝 a) S ∧
    TendstoUniformlyOn (fun b => deriv (deriv (StableHeat.F b)))
      (deriv (deriv (StableHeat.F a))) (𝓝 a) S ∧
    TendstoUniformly StableHeat.W (StableHeat.W a) (𝓝 a) :=
  ⟨joint_compact hS (fun x _ => actual_F_joint ha x),
    joint_compact hS (fun x _ => first_joint ha x),
    joint_compact hS (fun x _ => second_joint ha x),actual_W_uniform ha⟩

end Details

end Manuscript

#print axioms Manuscript.Details.point_second_derivative
#print axioms Manuscript.Details.second_joint
#print axioms Manuscript.Details.profile_C2_loc

