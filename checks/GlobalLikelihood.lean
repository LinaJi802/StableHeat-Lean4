import checks.FamilyLaw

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
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
variable (R : Ceiling Q N T s σ X Y E B) (hc : 0 < c) (hi : ∀ᵐ w ∂Q, c ≤ X 0 w)
local notation "Vˡ" => likeSeq N T s c σ X Y E
local notation "Vᵖ" => priorSeq N T s c σ X X₀ Y Y₀ E
local notation "Lᶜ" => along Vˡ
local notation "Lᵖ" => along Vᵖ
local notation "Iᶜ" => multiplicative Lᵖ (effLog s σ E)
local notation "Lʳ" => rawLike N s σ X Y E
include M R hc hi

lemma GapModel.family :
    Family Q N T ρ s σ E (sliceTimes T c σ X) Vˡ Vᵖ Lʳ (exp B) := by
  have h n := M.shield R.cut hc hi n
  have hle : ∀ n w, sliceTimes T c σ X n w ≤ σ w := fun _ _ => min_le_left _ _
  have hr n := R.reduce (h n).cut (hle n)
  refine ⟨R.cut,M.mark,fun n => (h n).cut,hle,M.exhaust R.cut c,?_,?_,?_,?_⟩
  · intro n
    filter_upwards [M.signature_path (h n) (hr n)] with w hw r _
    change exponential (logCurrent N T s (sliceTimes T c σ X n) X Y E) r w = _
    unfold exponential rawLike
    rw [min_eq_left ((min_le_right r _).trans (hle n w))]
    exact congrArg Real.exp (hw _)
  · exact ae_of_all _ fun w r _ => by simp [rawLike]
  · filter_upwards [R.cap] with w hw r ht
    rw [rawLike,abs_of_pos (exp_pos _)]
    exact Real.exp_le_exp.mpr (hw _ ⟨le_min ht.1 (R.cut.range w).1,min_le_right _ _⟩)
  · intro n
    exact exponential_rule M.balance (M.signature (h n) (hr n))

theorem GapModel.likelihood :
    Process Q N T ρ Lᶜ Lᵖ 0 Iᶜ :=
  (M.family R hc hi).process M.balance

theorem GapModel.version : ∀ᵐ w ∂Q, agrees T Lᶜ Lʳ w :=
  (M.family R hc hi).match_along

lemma GapModel.like_one : ∀ᵐ w ∂Q, Lᶜ 0 w = 1 := by
  filter_upwards [M.version R hc hi] with w hw
  rw [hw 0 ⟨le_rfl,R.cut.time⟩,rawLike,min_eq_left (R.cut.range w).1,
    signedLog_quiet N X Y E R.beginAt.1,Real.exp_zero]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.likelihood
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.version
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_one

