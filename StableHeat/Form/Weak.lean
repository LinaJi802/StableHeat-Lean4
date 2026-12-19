import StableHeat.Shooting.Continuity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.BumpFunction.Normed
open scoped ContDiff

/-!
# Weak differentiation on the line

The derivative in the form domain is taken against Lebesgue test functions.
We prove that every such pair has a locally absolutely continuous
representative with the given derivative almost everywhere.
-/
noncomputable section
namespace StableHeat.Form
open Set Filter Topology MeasureTheory Real
variable {f v φ : ℝ → ℝ}

/-- Distributional derivative tested on all smooth compactly supported functions. -/
def Weak (f v : ℝ → ℝ) : Prop := ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, deriv φ x * f x) = -(∫ x, φ x * v x)

def LocalAC (f : ℝ → ℝ) : Prop := ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval f (-R) R

lemma LocalAC.continuous (hf : LocalAC f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (hf (|x|+1) (by positivity)).continuousOn
  apply h.continuousAt
  rw [uIcc_of_le (by linarith [abs_nonneg x])]
  exact Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

lemma compact_interval (hs : HasCompactSupport φ) :
    ∃ R > 0, tsupport φ ⊆ Ioo (-R) R := by
  obtain ⟨R,h⟩ := (show IsCompact (tsupport φ) from hs).isBounded.subset_ball 0
  refine ⟨|R|+1, by positivity, fun x hx => ?_⟩
  have he := h hx
  rw [Metric.mem_ball, Real.dist_eq,sub_zero] at he
  exact abs_lt.mp (he.trans (by linarith [le_abs_self R]))

lemma compact_primitive (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hz : (∫ x, φ x) = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  obtain ⟨R,hR,h⟩ := compact_interval hs
  let ψ := fun x => ∫ t in (-R)..x, φ t
  have hd (x) : HasDerivAt ψ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      (hc.continuous.stronglyMeasurableAtFilter _ _) hc.continuous.continuousAt
  have he : deriv ψ = φ := funext fun x => (hd x).deriv
  refine ⟨ψ,contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,by rwa [he]⟩,?_,he⟩
  apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
  intro x hx
  rcases not_and_or.mp hx with hxl|hxr
  · have hh : x ≤ -R := le_of_not_ge hxl
    have hh' : EqOn φ (fun _ => 0) (uIcc (-R) x) := by
      rw [uIcc_of_ge hh]
      exact fun y hy => image_eq_zero_of_notMem_tsupport (fun hm => (h hm).1.not_ge hy.2)
    simp [ψ, intervalIntegral.integral_congr hh']
  · have hh : R ≤ x := le_of_not_ge hxr
    unfold ψ
    rw [intervalIntegral.integral_of_le (by linarith),← hz]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun hm => hy ⟨(h hm).1,(h hm).2.le.trans hh⟩

lemma weak_of_ac (hf : LocalAC f) (hd : ∀ᵐ x, HasDerivAt f (v x) x) : Weak f v := by
  intro φ hc hs
  obtain ⟨R,hR,h⟩ := compact_interval hs
  have h₁ : φ R = 0 := image_eq_zero_of_notMem_tsupport (fun hm => (h hm).2.false)
  have h₂ : φ (-R) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => (h hm).1.false)
  have he := (hf R hR.le).integral_mul_deriv_eq_deriv_mul
    (hc.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  rw [h₁,h₂,mul_zero,mul_zero,sub_zero,zero_sub,intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)] at he
  have hL : (∫ x in Ioc (-R) R, f x * deriv φ x) = ∫ x, deriv φ x * f x := by
    simp_rw [mul_comm (f _)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [deriv_of_notMem_tsupport (fun hm => hx (Ioo_subset_Ioc_self (h hm))),zero_mul]
  have hR' : (∫ x in Ioc (-R) R, deriv f x * φ x) = ∫ x, φ x * v x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (Ioo_subset_Ioc_self (h hm))),mul_zero])]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx.deriv, mul_comm]
  rw [hL, hR'] at he
  exact he

lemma weak_zero_const_aux (hf : LocallyIntegrable f volume) (hw : Weak f 0)
    (b : ℝ → ℝ) (cb : ContDiff ℝ ∞ b) (sb : HasCompactSupport b) (mb : (∫ x, b x) = 1) :
    ∃ c : ℝ, ∀ᵐ x, f x = c := by
  let c := ∫ x, b x * f x
  refine ⟨c,ae_eq_of_integral_contDiff_smul_eq hf
    (show LocallyIntegrable (fun _ => c) volume from continuous_const.locallyIntegrable) ?_⟩
  intro φ hc hs
  let d := ∫ x, φ x
  have hz : (∫ x, φ x - d * b x) = 0 := by
    rw [integral_sub (hc.continuous.integrable_of_hasCompactSupport hs)
      ((cb.continuous.integrable_of_hasCompactSupport sb).const_mul d),
      integral_const_mul,mb,mul_one,sub_self]
  have hcd : ContDiff ℝ ∞ (fun x => φ x - d * b x) := hc.sub (contDiff_const.mul cb)
  have hsd : HasCompactSupport (φ - (fun _ => d) * b) := hs.sub (sb.mul_left (f := fun _ => d))
  obtain ⟨ψ,cp,sp,ep⟩ := compact_primitive hcd hsd hz
  have he := hw ψ cp sp
  rw [ep] at he
  simp only [Pi.zero_apply,mul_zero,integral_zero,neg_zero,sub_mul,mul_assoc] at he
  have hφ : Integrable (fun x => φ x * f x) :=
    by simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hc.continuous hs
  have hb : Integrable (fun x => b x * f x) :=
    by simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport cb.continuous sb
  rw [integral_sub hφ (hb.const_mul d),integral_const_mul,sub_eq_zero] at he
  simp only [smul_eq_mul,integral_mul_const]
  exact he


lemma weak_zero_const (hf : LocallyIntegrable f volume) (hw : Weak f 0) :
    ∃ c : ℝ, ∀ᵐ x, f x = c := by
  let B : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num, by norm_num⟩
  exact weak_zero_const_aux hf hw (B.normed volume)
    B.contDiff_normed B.hasCompactSupport_normed B.integral_normed

theorem representative (hf : LocallyIntegrable f volume) (hv : LocallyIntegrable v volume)
    (hw : Weak f v) :
    ∃ g, LocalAC g ∧ (∀ᵐ x, HasDerivAt g (v x) x) ∧ f =ᵐ[volume] g := by
  let p (x : ℝ) := ∫ t in (0:ℝ)..x, v t
  have hp : LocalAC p := by
    intro R hR
    have hi : IntervalIntegrable v volume (-R) R :=
      intervalIntegrable_iff.mpr ((hv.integrableOn_isCompact isCompact_uIcc).mono_set
        uIoc_subset_uIcc)
    exact hi.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith,hR⟩)
  have hd : ∀ᵐ x, HasDerivAt p (v x) x :=
    (_root_.LocallyIntegrable.ae_hasDerivAt_integral hv).mono fun _ h => h 0
  have hpi : LocallyIntegrable p volume := hp.continuous.locallyIntegrable
  have hz : Weak (fun x => f x - p x) 0 := by
    intro φ hc hs
    have hdφ := (contDiff_infty_iff_deriv.mp hc).2.continuous
    have if' : Integrable (fun x => deriv φ x * f x) :=
      by simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hdφ hs.deriv
    have ip : Integrable (fun x => deriv φ x * p x) :=
      by simpa only [smul_eq_mul] using hpi.integrable_smul_left_of_hasCompactSupport hdφ hs.deriv
    simp_rw [mul_sub]
    rw [integral_sub if' ip,hw _ hc hs,weak_of_ac hp hd _ hc hs]
    simp
  obtain ⟨c,hc⟩ := weak_zero_const (hf.sub hpi) hz
  refine ⟨fun x => p x + c, fun R hR => (hp R hR).add
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval),?_,?_⟩
  · filter_upwards [hd] with x hx
    exact hx.add_const c
  · filter_upwards [hc] with x hx
    exact (sub_eq_iff_eq_add'.mp hx)

end StableHeat.Form
