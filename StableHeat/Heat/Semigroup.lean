import StableHeat.Form.Gaussian
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Heat semigroup on bounded Borel functions

The fixed Gaussian representation also works at time zero. The convolution
identity follows from the characteristic-function theorem in Mathlib.
-/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory ProbabilityTheory Topology Filter
open scoped NNReal

def P (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f (x + √t*y) ∂Form.m

structure BB (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

variable {f g : ℝ → ℝ} {t s : ℝ}

lemma param_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {h : X → Y → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun x => ∫ y, h x y ∂μ) :=
  hh.stronglyMeasurable.integral_prod_right'.measurable

lemma param_P {X : Type*} [MeasurableSpace X] {t x : X → ℝ} {F : X → ℝ → ℝ}
    (ht : Measurable t) (hx : Measurable x) (hf : Measurable (Function.uncurry F)) :
    Measurable (fun r => P (t r) (F r) (x r)) := by
  apply param_integral
  exact hf.comp (measurable_fst.prodMk ((hx.comp measurable_fst).add
    ((ht.comp measurable_fst).sqrt.mul measurable_snd)))

lemma P_meas (hf : Measurable f) (t) : Measurable (P t f) :=
  param_P (F := fun _ => f) measurable_const measurable_id (hf.comp measurable_snd)

lemma P_bound {C : ℝ} (h : ∀ x, |f x| ≤ C) (t x : ℝ) : |P t f x| ≤ C := by
  unfold P
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun y => ?_)).trans
  · simp
  · rw [Real.norm_eq_abs]
    exact h _

namespace BB

lemma of_nonneg (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) {C : ℝ} (hu : ∀ x, f x ≤ C) :
    BB f := ⟨hm, C, fun x => by rw [abs_of_nonneg (hn x)]; exact hu x⟩

lemma const (c : ℝ) : BB (fun _ => c) := ⟨measurable_const,|c|,fun _ => le_rfl⟩

lemma integrable (h : BB f) {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC⟩ := h.bound
  exact .of_bound h.meas.aestronglyMeasurable C (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma integral (h : BB f) (t x : ℝ) : Integrable (fun y => f (x + √t*y)) Form.m := by
  apply BB.integrable
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.meas.comp (by fun_prop : Measurable (fun y => x + √t*y)),C,fun _ => hC _⟩

lemma add (hf : BB f) (hg : BB g) : BB (fun x => f x + g x) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas,C+D,fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma sub (hf : BB f) (hg : BB g) : BB (fun x => f x - g x) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,C+D,fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

lemma scale (h : BB f) (c : ℝ) : BB (fun x => c * f x) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨measurable_const.mul h.meas, |c| * C, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)⟩

lemma pow (h : BB f) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, 0 ≤ f x) : BB (fun x => f x ^ a) := by
  obtain ⟨C,hC⟩ := h.bound
  exact BB.of_nonneg (h.meas.pow_const _) (fun x => rpow_nonneg (hf x) _) (C := C^a)
    (fun x => rpow_le_rpow (hf x) ((le_abs_self _).trans (hC _)) ha)

lemma propagate (h : BB f) (t) : BB (P t f) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨P_meas h.meas t,C,P_bound hC t⟩

lemma norm (h : BB f) : BB (fun x => |f x|) :=
  ⟨continuous_abs.measurable.comp h.meas,by simpa only [abs_abs] using h.bound⟩
end BB

@[simp] lemma P_const (c t x : ℝ) : P t (fun _ => c) x = c := by simp [P]
@[simp] lemma P_zero (f : ℝ → ℝ) : P 0 f = f := by ext; simp [P]

lemma P_scale (t c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    P t (fun y => c*f y) x = c * P t f x := integral_const_mul _ _

lemma P_mono (hf : BB f) (hg : BB g) (h : ∀ y, f y ≤ g y) (t x) :
    P t f x ≤ P t g x :=
  integral_mono (hf.integral t x) (hg.integral t x) (fun _ => h _)

lemma P_nonneg (hf : ∀ y, 0 ≤ f y) (t x) : 0 ≤ P t f x :=
  integral_nonneg fun _ => hf _

lemma P_add (hf : BB f) (hg : BB g) (t x) :
    P t (fun y => f y + g y) x = P t f x + P t g x :=
  integral_add (hf.integral _ _) (hg.integral _ _)

lemma P_sub (hf : BB f) (hg : BB g) (t x) :
    P t (fun y => f y - g y) x = P t f x - P t g x :=
  integral_sub (hf.integral _ _) (hg.integral _ _)

lemma abs_P (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    |P t f x| ≤ P t (fun y => |f y|) x := by
  simpa [P,Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := Form.m) (fun y => f (x + √t*y))

lemma P_gaussian (hf : Measurable f) (ht : 0 ≤ t) (x : ℝ) :
    P t f x = ∫ y, f y ∂gaussianReal x t.toNNReal := by
  have hm : Form.m.map (fun y => x + √t*y) = gaussianReal x t.toNNReal := by
    unfold Form.m
    rw [show (fun y => x + √t*y) = (fun y => x+y) ∘ (fun y => √t*y) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
      gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
    congr 1
    ext
    simp [sq_sqrt ht,Real.toNNReal_of_nonneg ht]
  rw [← hm,integral_map (by fun_prop) hf.aestronglyMeasurable]
  rfl

lemma semigroup (hf : BB f) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    P s (P t f) x = P (s+t) f x := by
  have he (y) : P t f y = ∫ z, f (y+z) ∂gaussianReal 0 t.toNNReal := by
    rw [P_gaussian hf.meas ht,← integral_map
      (show AEMeasurable (fun z => y+z) (gaussianReal 0 t.toNNReal) from by fun_prop)
      hf.meas.aestronglyMeasurable,gaussianReal_map_const_add,zero_add]
  have hi : Integrable f ((gaussianReal x s.toNNReal) ∗ (gaussianReal 0 t.toNNReal)) := by
    rw [gaussianReal_conv_gaussianReal]
    exact hf.integrable
  rw [P_gaussian (P_meas hf.meas _) hs,P_gaussian hf.meas (add_nonneg hs ht)]
  simp_rw [he]
  rw [← integral_conv hi,gaussianReal_conv_gaussianReal,add_zero,toNNReal_add hs ht]

lemma P_scale_space (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (t x : ℝ) :
    P t (fun y => f (√r*y)) x = P (r*t) f (√r*x) := by
  simp only [P,sqrt_mul hr,mul_add,mul_assoc]

end StableHeat.Heat
