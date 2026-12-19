import StableHeat.Cloud.Integral

/-! Exponential formula, with an event unchanged by insertions on
the support. No integrability of the random exponential is presumed. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function Filter Real
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m]
  {B : Set E} {A : Set (Config E)} {g : E → ℝ≥0∞} {Y : Config E → ℝ≥0∞} {r : ℝ}

def Fixed (B : Set E) (A : Set (Config E)) :=
  ∀ᵐ ω ∂prob m, ∀ x ∈ B, add m ω x ∈ A ↔ ω ∈ A

lemma on_event (hB : MeasurableSet B) (hf : m B < ∞) (hA : MeasurableSet A)
    (ha : Fixed m B A) (hm : Measurable Y) (hg : Measurable g)
    (hr : 0 ≤ r) (he : (∫⁻ x in B, g x ∂m) = ENNReal.ofReal r)
    (hy : ∀ᵐ ω ∂prob m, ∀ x ∈ B, Y (add m ω x) = g x*Y ω)
    (hz : ∀ ω, N ω B = 0 → Y ω = 1) :
    (∫⁻ ω in A, Y ω ∂prob m) = prob m A * ENNReal.ofReal (exp (r-m.real B)) := by
  have hx : (∫⁻ ω, A.indicator (fun _ => 1) ω ∂prob m) = prob m A :=
    lintegral_indicator_one hA
  have hi := generate m hB hf (measurable_const.indicator (f := fun _ => (1:ℝ≥0∞)) hA)
    (measurable_const (a := (1:ℝ≥0∞))) measureReal_nonneg
    (show (∫⁻ _ in B, (1:ℝ≥0∞) ∂m) = ENNReal.ofReal (m.real B) by
      rw [setLIntegral_one,measureReal_def,ENNReal.ofReal_toReal hf.ne]) (by
      filter_upwards [ha] with ω hw
      intro x hx
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem ((hw x hx).mpr hω),indicator_of_mem hω,one_mul]
      · rw [indicator_of_notMem (mt (hw x hx).mp hω),indicator_of_notMem hω,mul_zero])
  rw [hx] at hi
  have h := generate m hB hf (hm.indicator hA) hg hr he (by
    filter_upwards [ha,hy] with ω hw hu
    intro x hx
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem ((hw x hx).mpr hω),indicator_of_mem hω,hu x hx]
    · rw [indicator_of_notMem (mt (hw x hx).mp hω),indicator_of_notMem hω,mul_zero])
  have hc : coeff m B (A.indicator Y) 0 = coeff m B (A.indicator (fun _ => 1)) 0 := by
    apply lintegral_congr
    intro ω
    simp only [term,indicator_apply,Nat.cast_zero]
    by_cases he : N ω B = 0
    · by_cases hω : ω ∈ A <;> simp [he,hω,hz ω he]
    · simp [he]
  rw [← lintegral_indicator hA,h,hc,hi,mul_right_comm,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,add_sub_cancel]

lemma raw_int {f : E → ℝ} (hm : Measurable f) (hi : Integrable f m) :
    (∀ᵐ ω ∂prob m, Integrable f (N ω)) ∧
    Integrable (fun ω => ∫ x, f x ∂N ω) (prob m) ∧
    (∫ ω, ∫ x, f x ∂N ω ∂prob m) = ∫ x, f x ∂m := by
  have hj : Integrable (fun p : Config E × E => f p.2) ((prob m).prod m) :=
    hi.comp_snd _
  obtain ⟨h₁,h₂,h₃⟩ := integral_transfer m (F := fun _ => f) (hm.comp measurable_snd) hj
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  rw [integral_prod _ hj]
  simp

end StableHeat.Cloud
