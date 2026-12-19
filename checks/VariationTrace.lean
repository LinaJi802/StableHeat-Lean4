import checks.ClassicalVariation

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
variable (H : Input a L f)
include H

lemma Input.B_integrable (ht : 0 < t) : Integrable (B a L f t) := by
  have hi : Integrable (K t) := by simpa using K_integrable ht 0
  refine hi.mono' (H.B_trajectory.bb _ ht).meas.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (H.B_pos ht x)]
  exact (H.B_bounds ht x).2

lemma Input.B_gaussian :
    ∃ C ≥ 0, ∀ t > 0, ∀ x, K t x ≤ E C t * B a L f t x := by
  obtain ⟨c,hc,hb⟩ := H.cap zero_le_one
  exact ⟨c,hc,fun t ht x => (H.lower one_pos ht hc (fun r hr => hb r hr.1) x).trans
    (mul_le_mul_of_nonneg_left (H.secant_right one_pos ht _) (E_pos _ _).le)⟩

lemma Input.B_error (hg : BB g) (hb : ∀ x, |g x| ≤ D)
    (hc : 0 ≤ C) (he : ∀ x, K t x ≤ E C t * B a L f t x) (ht : 0 < t) :
    |(∫ x, B a L f t x * g x) - P t g 0| ≤ (E C t - 1)*D := by
  have hE : 1 ≤ E C t := (E_zero C).symm.trans_le (E_mono hc ht.le)
  have hk : Integrable (K t) := by simpa using K_integrable ht 0
  have hm : ∀ᵐ x ∂volume, ‖g x‖ ≤ D := ae_of_all _ fun x => (norm_eq_abs _).trans_le (hb x)
  have h₁ := (H.B_integrable ht).mul_bdd hg.meas.aestronglyMeasurable hm
  have h₂ := hk.mul_bdd hg.meas.aestronglyMeasurable hm
  have h₃ := hk.const_mul ((E C t - 1)*D)
  have hi : (∫ x, K t x) = 1 := by simpa using K_mass ht 0
  rw [P_density hg.meas ht]
  simp only [sub_zero,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) h₃ (ae_of_all _ fun x => ?_)).trans_eq ?_)
  swap
  · rw [integral_const_mul,hi,mul_one]
  have hx := (H.B_bounds ht x).2
  dsimp only
  rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx)]
  have hu : K t x - B a L f t x ≤ (E C t - 1)*K t x := by
    nlinarith only [he x,mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hx)]
  rw [mul_right_comm (E C t-1) D]
  exact mul_le_mul hu (hb _) (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hE) (K_pos ht _).le)

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.B_integrable
#print axioms StableHeat.Mix.Input.B_gaussian
#print axioms StableHeat.Mix.Input.B_error

