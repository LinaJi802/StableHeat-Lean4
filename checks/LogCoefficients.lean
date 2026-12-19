import checks.PaidEnergy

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

def factorLog (E : Fee Ω) (q : Ω × Mark) := log (factor (8/9) (E q))

lemma factorLog_mark (he : MarkReal ℱ E) : MarkReal ℱ (factorLog E) :=
  he.unary (f := fun v => log (factor (8/9) v)) (by unfold factor; fun_prop)

omit m in
lemma like_after (ρ ρ' : Ω × Mark → ℝ≥0∞) (s : ℝ) (E : Fee Ω) :
    after s (likeDrift ρ ρ' s E) = likeDrift ρ ρ' s E := by
  funext q
  by_cases h : s < q.2.1
  · exact ite_eq_left h
  simp [likeDrift,revised,compRate,likeJump,after,h]

variable {x z d : ℝ}
local notation "ρ₁" => gainFactor s σ E * ρ

omit m in
theorem log_coefficients {q : Ω × Mark} (hs : s < q.2.1) (ht : q.2.1 ≤ σ q.1)
    (he : 0 ≤ E q) (hw : E q = boost d x z)
    (hr : (ρ q).toReal = exp (-(v*z))*(1+E q)) :
    likeDrift ρ ρ₁ s E q = entropyRate d v x z ∧
    bracket ρ₁ (factorLog E) q = variation d v x z ∧
    logBill ρ ρ₁ q = drift (8/9) d v x z ∧
    bracket ρ₁ (realLog ρ) q = Sampling.bracket (8/9) d v x z := by
  have hl : realLog ρ q = jump d v x z := by
    rw [realLog,hr,Real.log_mul (exp_pos _).ne' (by positivity),Real.log_exp,jump,← hw]
    ring
  have hu : ((ρ₁) q).toReal = tilt (8/9) d v x z := by
    rw [Pi.mul_apply,ENNReal.toReal_mul,gain_real hs ht he,hr,tilt,← hw,factor]
    field_simp
  refine ⟨?_,?_,?_,?_⟩
  · rw [likeDrift_value hs ht he,hr,entropyRate,← hw,mul_assoc]
  · rw [bracket,impulse,hu,tilt,factorLog,variation,← hw,mul_assoc]
  · rw [logBill,hl,hu,hr,drift,← hw]
    ring
  rw [bracket,impulse,hu,hl,Sampling.bracket]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.factorLog_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.like_after
#print axioms StableHeat.Growth.Sampling.Quadratic.log_coefficients

