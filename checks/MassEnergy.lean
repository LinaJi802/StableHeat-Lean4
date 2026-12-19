import checks.DilationEnergy

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

open Sobolev (entry entry_ae norm_ae scalar)
open scoped InnerProductSpace

lemma mean_bound (hf : MemLp f 2 m) : (∫ x, f x ∂m) ≤ √(normSq f) := by
  have hm : MemLp (fun _ : ℝ => (1:ℝ)) 2 m := memLp_const 1
  have hn : ‖entry hm‖ = 1 := by
    have h : ‖entry hm‖^2 = 1 := by
      rw [norm_ae (entry_ae hm),normSq]
      simp
    nlinarith [norm_nonneg (entry hm)]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (entry hm) (entry hf))
  rw [scalar (entry_ae hm) (entry_ae hf),hn,one_mul] at h
  rw [← norm_ae (entry_ae hf),sqrt_sq (norm_nonneg _)]
  simpa only [one_mul] using h

lemma mass_eq (hs : 0 < s) (hf : Measurable f) :
    (∫ x, f x) = ∫ x, renorm s f x ∂m := by
  have he : (∫ x, renorm s f x ∂m) = P s (fun y => f y / K s y) 0 := by
    simp [P,renorm]
  rw [he,P_density (by have hm := slice K_meas s; fun_prop) hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_zero,mul_div_cancel₀ _ (K_pos hs x).ne']

lemma mass_mem (hs : 0 < s) (hf : MemLp (renorm s f) 2 m) :
    Integrable f := by
  have hi := gaussian_integrable.mp (hf.integrable (by norm_num))
  have hz := Form.Z_pos
  have hp := sqrt_pos_of_pos hs
  have e (x) : weight x * renorm s f x = (√s/Form.Z) * f (√s*x) := by
    have hw := weight_pos x
    rw [renorm,Gap.K_gauss hs]
    field_simp
  simp_rw [e] at hi
  rw [← integrable_comp_mul_left_iff f hp.ne']
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_pos hp hz).ne')
    (fun x => f (√s*x))).mp hi

theorem smooth_mass (hs : 0 < s) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hi : MemLp (renorm s f) 2 m) (ht : 0 < t) (x) :
    P t f x ≤ Form.Z / √t * √(normSq (renorm s f)) := by
  rw [P_density hf ht]
  refine le_trans (b := Form.Z / √t * ∫ y, f y) ?_
    (mul_le_mul_of_nonneg_left ((mass_eq hs hf).trans_le (mean_bound hi))
      (div_nonneg Form.Z_pos.le (sqrt_nonneg _)))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ (fun y => mul_nonneg (K_pos ht _).le (hn y)))
    ((mass_mem hs hi).const_mul _) (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (K_bound ht _) (hn y))

theorem Subheat.smooth_energy (U : Subheat 1 u) (hw : Width d D u)
    (hs : 1 ≤ s) (ht : s < t) (x) :
    u t x ≤ Form.Z / √(t-s) * √(energy u s) :=
  ((U.restrict hs).free ht.le x).trans (smooth_mass (zero_lt_one.trans_le hs)
    (U.data hs).meas (U.nn s hs) (U.state_mem hw hs) (sub_pos.mpr ht) x)

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.mean_bound
#print axioms Manuscript.LinearEstimate.mass_eq
#print axioms Manuscript.LinearEstimate.mass_mem
#print axioms Manuscript.LinearEstimate.smooth_mass
#print axioms Manuscript.LinearEstimate.Subheat.smooth_energy

