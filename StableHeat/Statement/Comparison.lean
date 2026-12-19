import StableHeat.Statement.Absorption

/-! Lemma 2.1 and compatibility of the measure and function notations. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Function Heat
variable {a L s t : ℝ} {u v w Q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

theorem measure_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => kernel t (x-y)) μ := by
  simp only [kernel_eq]
  exact K_input μ ht x

theorem function_integrable (hf : BorelData f) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => kernel t (x-y)*f y) := by
  obtain ⟨C,hC⟩ := (borel_iff.mp hf).bound
  simp only [kernel_sub]
  apply (K_integrable ht x).mul_bdd (c := C) hf.1.aestronglyMeasurable
  exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hC y

theorem density_compatibility (ha : a ∈ Ioo (1:ℝ) 2) (hf : BorelData f)
    [IsFiniteMeasure μ] (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ht : 0 < t) :
    diffuseMeasure μ t = diffuse f t ∧ measureV a μ t = functionV a f t := by
  have hd := borel_iff.mp hf
  have he : ∀ s > 0, ∀ x, diffuseMeasure μ s x = diffuse f s x := by
    intro s hs x
    rw [diffuse,diffuseMeasure,ite_eq_left hs,hμ,integral_withDensity_eq_integral_toReal_smul
      hf.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hd.nn _),smul_eq_mul,mul_comm]
  refine ⟨funext (he t ht),?_⟩
  rw [diffuseMeasure_eq,diffuse_eq hf.1] at he
  exact V_congr ha (Free.of_measure μ) (Free.of_function hd.toBB hd.nn) he ht

theorem semigroup (ha : a ∈ Ioo (1:ℝ) 2) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : 0 < s) (ht : 0 < t) :
    BorelData (measureV a μ s) ∧ functionV a (measureV a μ s) t = measureV a μ (t+s) := by
  have hQ := Free.of_measure μ
  have hv := V_mild ha hQ
  exact ⟨borel_iff.mpr ⟨hv.within.bb hQ hs,hv.nn _ hs⟩,measure_flow ha μ hs ht⟩

theorem subadditive (ha : a ∈ Ioo (1:ℝ) 2) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ht : 0 < t) (x) :
    0 ≤ measureV a (μ+ν) t x - measureV a μ t x ∧
    measureV a (μ+ν) t x - measureV a μ t x ≤ measureV a ν t x ∧
    measureV a ν t x ≤ ∫ y, kernel t (x-y) ∂ν := by
  simp only [kernel_eq]
  exact measure_subadd ha μ ν ht x

theorem comparison (ha : a ∈ Ioo (1:ℝ) 2) (hf : BorelData f) (hg : BorelData g)
    (ht : 0 < t) (x) :
    max (functionV a f t x - functionV a g t x) 0 ≤
      ∫ y, kernel t (x-y) * max (f y - g y) 0 := by
  have h := borel_iff.mp hf
  have k := borel_iff.mp hg
  simp only [kernel_sub]
  rw [← P_density (f := fun y => max (f y - g y) 0) ((hf.1.sub hg.1).max measurable_const) ht]
  exact function_comparison ha h.toBB k.toBB h.nn k.nn ht x

end StableHeat.Statement
