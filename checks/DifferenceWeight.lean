import checks.ShiftIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

def kernelGap (a d r : ℝ) := kernelDensity a 0 r - kernelDensity a d r

lemma gapWeight_nn (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ kernelGap a d r := sub_nonneg.mpr (kernelDensity_le ha hd hr)

lemma gapWeight_meas (a d : ℝ) : Measurable (kernelGap a d) := by
  unfold kernelGap kernelDensity
  fun_prop

theorem shift_difference (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d)
    (hm : Measurable f) (h₀ : f 0 = 0) (hn : ∀ r, 0 ≤ f r)
    (hi : Integrable f (nu a)) (hj : Integrable (fun z => f (shifted d z)) (nu a)) :
    Integrable (fun r => f r * kernelGap a d r) positives ∧
    (∫ r, f r * kernelGap a d r ∂positives) = ∫ z, f z - f (shifted d z) ∂nu a := by
  have h0 : f =ᵐ[nu a] (fun z => f (shifted 0 z)) :=
    (Levy.ae_pos a).mono fun _ hz => congrArg f (shift_zero hz).symm
  obtain ⟨ht,he⟩ := density_change ha le_rfl hm h₀ hn (hi.congr h0)
  obtain ⟨hu,hg⟩ := density_change ha hd hm h₀ hn hj
  simp only [kernelGap,mul_sub]
  refine ⟨ht.sub hu,?_⟩
  rw [integral_sub ht hu,he,hg,← integral_congr_ae h0,integral_sub hi hj]

lemma laplace_gap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : 0 ≤ v) :
    Integrable (fun r => κ (v*r)*kernelGap a d r) positives ∧
    (∫ r, κ (v*r)*kernelGap a d r ∂positives) = v^a - Cut.ψ a d v := by
  have hi := SPDE.Ito.κ_int ha hv
  have hj : Integrable (fun z => κ (v*shifted d z)) (nu a) := (Cut.ψ_bounds ha hd hv).1
  obtain ⟨ht,he⟩ := shift_difference ha hd.le (f := fun z => κ (v*z))
    (by unfold κ; fun_prop) (by simp) (fun _ => κ_nn _) hi hj
  rw [integral_sub hi hj,show (∫ z, κ (v*z) ∂nu a) = v^a from Levy.laplace ha hv] at he
  exact ⟨ht,he⟩

lemma kappa_half {t : ℝ} (ht : 0 ≤ t) : κ t ≤ t^2/2 := by
  have h : 0^2/2-κ 0 ≤ t^2/2-κ t := by
    refine inc_of_hasDeriv (f := fun z => z^2/2-κ z) ht (by unfold κ; fun_prop) ?_
    intro z _
    refine ⟨_,(((hasDerivAt_id' z).pow 2).div_const 2).sub
      (((hasDerivAt_id' z).neg.exp.sub_const _).add (hasDerivAt_id' z)),?_⟩
    simp only [Pi.neg_apply]
    linarith only [add_one_le_exp (-z)]
  simp only [κ_zero] at h
  linarith only [h]

end Details

end Manuscript

#print axioms Manuscript.Details.gapWeight_nn
#print axioms Manuscript.Details.gapWeight_meas
#print axioms Manuscript.Details.shift_difference
#print axioms Manuscript.Details.laplace_gap
#print axioms Manuscript.Details.kappa_half

