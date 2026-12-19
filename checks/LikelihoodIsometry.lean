import checks.LikelihoodDrift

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


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable (R : Ceiling Q N T s σ X Y E B) (hc : 0 < c) (hi : ∀ᵐ w ∂Q, c ≤ X 0 w)
include M R hc hi
local notation "Hʳ" => localTilt Q N T s σ X Y E
local notation "β₁" => gainFactor s σ E
local notation "ρ₁" => gainFactor s σ E * ρ

theorem GapModel.like_terminal
    (hk : Integrable (bracket ρ₁ (effLog s σ E)) (roll Hʳ a 0 T)) :
    TerminalIntegral Hʳ N T ρ₁
      (residualAt a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E) σ)
      (effLog s σ E) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have he : ∀ᵐ w ∂Hʳ, ∀ᶠ n in atTop, sliceTimes T c σ X n w = σ w :=
    S.history.ac.ae_le (M.exhaust R.cut c)
  have hl : ∀ n w, sliceTimes T c σ X n w ≤ σ w := fun _ _ => min_le_left _ _
  apply TerminalIntegral.localize S.tilted he hl hk
  intro n
  have h := M.shield R.cut hc hi n
  exact S.signature M h (R.reduce h.cut (hl n))

theorem GapModel.like_norm
    (hk : Integrable (bracket ρ₁ (effLog s σ E)) (roll Hʳ a 0 T)) :
    IsometryAt Hʳ
      (residualAt a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E) σ)
      (fun w => built (pace a (bracket ρ₁ (likeJump s E))) (σ w) w) := by
  have := M.local_prob R hc hi
  exact TerminalIntegral.local_norm (M.shift R hc hi).tilted R.cut (M.like_terminal R hc hi hk)

omit M R hc hi [IsProbabilityMeasure P] [IsProbabilityMeasure Q] m in
lemma likeDrift_value {q : Ω × Mark} (hu : s < q.2.1) (hv : q.2.1 ≤ σ q.1)
    (he : 0 ≤ E q) :
    likeDrift ρ ρ₁ s E q = (ρ q).toReal * ent (factor (8/9) (E q)) := by
  have hp : 0 < factor (8/9) (E q) := (by norm_num : (0:ℝ) < 8/9).trans_le
    (factor_range (b := 8/9) (by constructor <;> norm_num) he).1
  simp only [likeDrift,compRate,revised,likeJump,after,ite_eq_left hu,ent,
    Pi.mul_apply,ENNReal.toReal_mul,gain_real hu hv he,Real.exp_log hp]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_norm
#print axioms StableHeat.Growth.Sampling.Quadratic.likeDrift_value

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_terminal

