import StableHeat.Geometric.Integral

/-! A real bound for a nonnegative integral, with all the hypotheses
needed for ordinary and nonnegative Fubini. -/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

structure Budget {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ᵐ[μ] f
  int : Integrable f μ
  le : (∫ w, f w ∂μ) ≤ C

namespace Budget
variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {μ : Measure S} {ν : Measure U}
  {f g : S → ℝ} {b c d : ℝ}

lemma pos (h : Budget μ f b) : 0 ≤ b := (integral_nonneg_of_ae h.nn).trans h.le
lemma bigger (h : Budget μ f b) (hbc : b ≤ c) : Budget μ f c := ⟨h.nn,h.int,h.le.trans hbc⟩

lemma transfer (h : Budget μ f b) (he : f =ᵐ[μ] g) : Budget μ g b :=
  ⟨h.nn.trans_eq he,h.int.congr he,(integral_congr_ae he).symm.trans_le h.le⟩

lemma mono (h : Budget μ f b) (hm : Measurable g) (hn : 0 ≤ᵐ[μ] g)
    (he : g ≤ᵐ[μ] f) : Budget μ g b := by
  refine ⟨hn,h.int.mono' hm.aestronglyMeasurable ?_,(integral_mono_of_nonneg hn h.int he).trans h.le⟩
  filter_upwards [hn,he] with w hw hh
  rw [Real.norm_eq_abs,abs_of_nonneg hw]
  exact hh

lemma add (h : Budget μ f b) (k : Budget μ g c) :
    Budget μ (fun w => f w+g w) (b+c) := by
  refine ⟨?_,h.int.add k.int,?_⟩
  · filter_upwards [h.nn,k.nn] with w hw h'w
    exact add_nonneg hw h'w
  · rw [integral_add h.int k.int]; exact add_le_add h.le k.le

lemma scale (h : Budget μ f b) (hc : 0 ≤ c) :
    Budget μ (fun w => c*f w) (c*b) := by
  refine ⟨h.nn.mono fun _ hw => mul_nonneg hc hw,h.int.const_mul _,?_⟩
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le hc

lemma cap (h : Budget μ f b) :
    (∫⁻ w, ENNReal.ofReal (f w) ∂μ) ≤ ENNReal.ofReal b :=
  (ofReal_integral_eq_lintegral_ofReal h.int h.nn).symm.trans_le (ENNReal.ofReal_le_ofReal h.le)

lemma of_cap (hm : Measurable f) (hn : 0 ≤ᵐ[μ] f) (hb : 0 ≤ b)
    (h : (∫⁻ w, ENNReal.ofReal (f w) ∂μ) ≤ ENNReal.ofReal b) : Budget μ f b := by
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hn,hi,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]; exact h

lemma prod [SFinite ν] {F : S × U → ℝ} (hm : Measurable F) (hn : 0 ≤ᵐ[μ.prod ν] F)
    (h : Budget μ f b) (he : ∀ᵐ s ∂μ, Budget ν (fun u => F (s,u)) (f s)) :
    Budget (μ.prod ν) F b := by
  apply of_cap hm hn h.pos
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  exact (lintegral_mono_ae (he.mono fun _ hw => hw.cap)).trans h.cap

lemma constant (μ : Measure S) [IsFiniteMeasure μ] (hb : 0 ≤ b) :
    Budget μ (fun _ => b) (μ.real univ * b) :=
  ⟨ae_of_all _ fun _ => hb,integrable_const _,by rw [integral_const,smul_eq_mul]⟩

lemma uniform [SFinite ν] [IsFiniteMeasure μ] {F : S × U → ℝ} (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hb : 0 ≤ b)
    (he : ∀ᵐ s ∂μ, Budget ν (fun u => F (s,u)) b) :
    Budget (μ.prod ν) F (μ.real univ * b) :=
  prod hm (ae_of_all _ hn) (constant μ hb) he

end Budget
end StableHeat
