import StableHeat.SPDE.Grid
import Mathlib.Analysis.Calculus.DSlope

/-!
# Turning a conditional exponential identity into a generator identity

The secant factor on a dyadic cell makes the expectation telescope
exactly. Only right continuity of the terminal observation and absolute
integrability of the rate are needed for the pathwise limit.
-/
noncomputable section
namespace StableHeat.SPDE.Mesh
open Set MeasureTheory Filter Topology Real Grid
variable {s t T z r K B : ℝ} {d y : ℝ → ℝ}

def sec (x : ℝ) := dslope Real.exp 0 (-x)
lemma sec_mul (x : ℝ) : sec x * x = 1 - exp (-x) := by
  have h := sub_smul_dslope Real.exp 0 (-x)
  rw [smul_eq_mul,sub_zero,exp_zero,neg_mul] at h
  unfold sec; linarith
@[simp] lemma sec_zero : sec 0 = 1 := by simp [sec]
lemma sec_cont : Continuous sec := by
  have hc : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ,continuousOn_dslope (univ_mem)]
    exact ⟨Real.continuous_exp.continuousOn, Real.differentiableAt_exp⟩
  exact hc.comp continuous_id'.neg

def term (y d : ℝ → ℝ) : Signal :=
  fun a b r => y b * sec (∫ v in Ioc a b, d v) * d r

def approx (y d : ℝ → ℝ) (n : ℕ) (T s t : ℝ) := block (term y d) n T s t

lemma good (y : ℝ → ℝ) (hd : IntegrableOn d (Ioc 0 T)) : Good T (term y d) :=
  fun _ _ _ _ => hd.const_mul _

lemma start (hs : s ≤ t) (ht : t ≤ T) (y d : ℝ → ℝ) :
    approx y d 0 T s t = y t - y t * exp (-(∫ r in Ioc s t, d r)) := by
  simp only [approx,block,sample,term,cell,min_eq_left (hs.trans ht),min_eq_left ht,
    integral_const_mul,mul_assoc,sec_mul,mul_sub,mul_one]

lemma small_interval (hd : IntegrableOn d (Ioc 0 T)) (hs : 0 ≤ s) (ht : t ≤ T)
    (hr : r ∈ Ioc s t) :
    Tendsto (fun n => ∫ v in Ioc (cell n s t r).1 (cell n s t r).2, d v)
      atTop (𝓝 0) := by
  have hi := hd.mono_set (Ioc_subset_Ioc hs ht)
  have h := intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
    r (Ioc_subset_Icc_self hr)
  have hc := converges hr
  have h₂ : Tendsto (fun n => (cell n s t r).2) atTop (𝓝[Icc s t] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.2.mono_right nhdsWithin_le_nhds,
      .of_forall fun n => (cells n hr).2⟩
  have h₃ := (h.tendsto.comp h₂).sub (h.tendsto.comp hc.1)
  rw [sub_self] at h₃
  refine h₃.congr' (.of_forall fun n => ?_)
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := bounds n hr
  have hab := h₂.trans h₃
  simp only [Function.comp_apply]
  rw [← Ioc_union_Ioc_eq_Ioc h₁ hab, setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right (hab.trans h₄)))
    (hi.mono_set (Ioc_subset_Ioc h₁ h₄)),add_sub_cancel_left]

structure Control (T K : ℝ) (y d : ℝ → ℝ) : Prop where
  right : ∀ r ∈ Ioc 0 T, ContinuousWithinAt y (Ici r) r
  unit : ∀ r ∈ Icc 0 T, |y r| ≤ 1
  int : IntegrableOn d (Ioc 0 T)
  variation : (∫ r in Ioc 0 T, |d r|) ≤ K

namespace Control
lemma dominates (h : Control T K y d) (hs : 0 ≤ s) (ht : t ≤ T)
    (hb : ∀ z ∈ Icc (-K) K, |sec z| ≤ B) (n) (hr : r ∈ Ioc s t) :
    ‖sample (term y d) n s t r‖ ≤ B * |d r| := by
  obtain ⟨h₁,_,_,h₄,_⟩ := bounds n hr
  have hc : |∫ v in Ioc (cell n s t r).1 (cell n s t r).2, d v| ≤ K :=
    abs_integral_le_integral_abs.trans ((setIntegral_mono_set h.int.abs
      (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ fun _ hv => Ioc_subset_Ioc (hs.trans h₁) (h₄.trans ht) hv)).trans h.variation)
  simp only [Real.norm_eq_abs,sample,term,abs_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (h.unit _ (Icc_subset_Icc hs ht (cells n hr).2))).trans (hb _ (abs_le.mp hc))) (abs_nonneg _)

lemma limit (h : Control T K y d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : ∀ z ∈ Icc (-K) K, |sec z| ≤ B) :
    Tendsto (fun n => approx y d n T s t) atTop (𝓝 (∫ r in Ioc s t, y r * d r)) := by
  have hi := (good y h.int).integrable hs hst ht T
  simp only [min_eq_left (hst.trans ht),min_eq_left ht] at hi
  simp only [approx,block,min_eq_left (hst.trans ht),min_eq_left ht]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    (((h.int.mono_set (Ioc_subset_Ioc hs ht)).abs).const_mul B)
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => h.dominates hs ht hb n hr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h₁ := (h.right r (Ioc_subset_Ioc hs ht hr)).tendsto.comp (converges hr).2
  have h₂ := (sec_cont.tendsto _).comp (small_interval h.int hs ht hr)
  simpa only [sec_zero,mul_one] using! (h₁.mul h₂).mul_const (d r)

lemma bound (h : Control T K y d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hB : 0 ≤ B) (hb : ∀ z ∈ Icc (-K) K, |sec z| ≤ B) (n) :
    ‖approx y d n T s t‖ ≤ B*K := by
  have hi := (good y h.int).integrable hs hst ht T n
  simp only [min_eq_left (hst.trans ht),min_eq_left ht] at hi
  simp only [approx,block,min_eq_left (hst.trans ht),min_eq_left ht]
  refine norm_integral_le_integral_norm _ |>.trans
    ((integral_mono_ae hi.norm (((h.int.mono_set (Ioc_subset_Ioc hs ht)).abs).const_mul B)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => h.dominates hs ht hb n hr)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set h.int.abs
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hv => Ioc_subset_Ioc hs ht hv)).trans
      h.variation) hB
end Control
end StableHeat.SPDE.Mesh
