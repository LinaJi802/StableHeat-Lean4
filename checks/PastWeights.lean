import checks.ExpectedRemainder

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}

abbrev Track (Ω : Type*) := ℝ → Ω → ℝ
abbrev Fee (Ω : Type*) := Ω × Mark → ℝ
abbrev Edges (Ω : Type*) := Ω → ℝ → ℝ → ℝ

def move (X : Track Ω) (w : Ω) (l r : ℝ) := X r w - X l w

structure Weight (ℱ : Filtration ℝ m) (Q : Measure Ω) (s : ℝ) (W : Ω → ℝ) : Prop where
  past : Measurable[ℱ s] W
  bound : ∃ B : ℝ, ∀ᵐ w ∂Q, |W w| ≤ B

namespace Weight

lemma const (ℱ : Filtration ℝ m) (Q : Measure Ω) (s c : ℝ) :
    Weight ℱ Q s (fun _ => c) :=
  ⟨measurable_const,|c|,ae_of_all _ fun _ => le_rfl⟩

lemma meas (hw : Weight ℱ Q s W) : Measurable W :=
  hw.past.mono (ℱ.le s) le_rfl

lemma later (hw : Weight ℱ Q s W) (h : s ≤ t) : Weight ℱ Q t W :=
  ⟨hw.past.mono (ℱ.mono h) le_rfl,hw.bound⟩

lemma mul (hw : Weight ℱ Q s W) (hu : Weight ℱ Q s W') :
    Weight ℱ Q s (fun w => W w * W' w) := by
  obtain ⟨B,hB⟩ := hw.bound
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨Measurable.mul hw.past hu.past,B*C,?_⟩
  filter_upwards [hB,hC] with w h₁ h₂
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

lemma plus (hw : Weight ℱ Q s W) : Weight ℱ Q s (fun w => max (W w) 0) := by
  obtain ⟨B,hB⟩ := hw.bound
  refine ⟨Measurable.max hw.past measurable_const,B,?_⟩
  filter_upwards [hB] with w h
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans h) ((abs_nonneg _).trans h)

lemma minus (hw : Weight ℱ Q s W) : Weight ℱ Q s (fun w => -W w) := by
  obtain ⟨B,hB⟩ := hw.bound
  exact ⟨Measurable.neg hw.past,B,hB.mono fun w h => by simpa using h⟩

lemma int [IsFiniteMeasure Q] (hw : Weight ℱ Q s W) : Integrable W Q := by
  obtain ⟨B,hB⟩ := hw.bound
  exact Integrable.of_bound hw.meas.aestronglyMeasurable B
    (hB.mono fun _ h => by rwa [Real.norm_eq_abs])

lemma prod_int (hw : Weight ℱ Q s W) (hu : Integrable W' Q) :
    Integrable (fun w => W w * W' w) Q := by
  obtain ⟨B,hB⟩ := hw.bound
  exact hu.bdd_mul hw.meas.aestronglyMeasurable
    (c := B) (hB.mono fun _ h => by rwa [Real.norm_eq_abs])

lemma lift (hw : Weight ℱ Q s W) (hi : Integrable G (roll Q a u v)) :
    Integrable (fun q => W q.1 * G q) (roll Q a u v) := by
  obtain ⟨B,hB⟩ := hw.bound
  exact hi.bdd_mul (hw.meas.comp measurable_fst).aestronglyMeasurable
    (c := B) ((roll_event hB _ _ _).mono fun _ h => by rwa [Real.norm_eq_abs])

end Weight

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Weight.mul
#print axioms StableHeat.Growth.Sampling.Quadratic.Weight.lift

