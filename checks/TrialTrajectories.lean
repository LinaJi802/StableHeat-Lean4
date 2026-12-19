import checks.BarrierComparison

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

lemma front_amplitude : Amplitude (fun t => Form.Z / √t)
    (fun t => -(Form.Z / √t)/(2*t)) := by
  refine ⟨fun _ ht => front_derivative ht,fun t ht => ?_⟩
  fun_prop (disch := positivity)

lemma kernel_trajectory : Trajectory K (fun _ _ => 0) := by
  have h := zoom_trajectory (Linear.shape_E (show (0:ℝ) < 1/2 by norm_num)).some front_amplitude
  have he : zoom (fun t => Form.Z / √t) (Linear.E (1/2)) = K :=
    funext fun t => funext fun x => (kernel_zoom t x).symm
  rw [he] at h
  apply h.replace
  intro t ht x
  have h₀ := product_residual ht (hasDerivAt_const t (1:ℝ)) x
  simpa using h₀

lemma lower_amplitude (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) :
    Amplitude (lowerAmplitude a L)
      (fun t => -(K t 0 ^ (a-1))*lowerAmplitude a L t ^ a) := by
  refine ⟨fun _ ht => amplitude_derivative ha hL ht,fun t ht => ?_⟩
  have h₁ : ContinuousAt (fun t => K t 0) t := by
    simp_rw [kernel_center]
    exact (front_derivative ht).continuousAt
  have h₂ := (amplitude_derivative ha hL ht).continuousAt
  exact (h₁.rpow_const (.inl (K_pos ht _).ne')).neg.mul
    (h₂.rpow_const (.inl (lower_positive ha hL ht).ne'))

def lowerTrial (a L t x : ℝ) := lowerAmplitude a L t * K t x

theorem lower_trajectory (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) :
    Trajectory (lowerTrial a L) (parabolic (lowerTrial a L)) := by
  apply (kernel_trajectory.multiply (lower_amplitude ha hL)).replace
  intro t ht x
  unfold lowerTrial
  rw [product_residual ht (amplitude_derivative ha hL ht),mul_zero,add_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.front_amplitude
#print axioms Manuscript.Details.kernel_trajectory
#print axioms Manuscript.Details.lower_amplitude
#print axioms Manuscript.Details.lowerTrial
#print axioms Manuscript.Details.lower_trajectory

