import checks.LocalTilt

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

local notation "Hʳ" => localTilt Q N T s σ X Y E
local notation "β₁" => gainFactor s σ E

lemma GapModel.past (hr : r ∈ Icc (0:ℝ) s) (hA : MeasurableSet[ℱ r] A) :
    Hʳ A = Q A := by
  have ht : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans R.beginAt.2⟩
  rw [(M.history R hc hi).past r ht A hA]
  calc
    _ = ∫⁻ _w in A, (1 : ℝ≥0∞) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (M.version R hc hi)] with w hw
      rw [high,hw _ ht,rawLike,signedLog_quiet N X Y E ((min_le_left _ _).trans hr.2)]
      simp
    _ = _ := by simp

omit M R hc hi [IsProbabilityMeasure P] [IsFiniteMeasure Q] in
lemma revised_test {ρ' : Ω × Mark → ℝ≥0∞} (h : MarkTest ℱ ρ) (h' : MarkTest ℱ ρ')
    (hd : MarkReal ℱ D) (hj : MarkReal ℱ J) :
    MarkReal ℱ (revised ρ ρ' D J) :=
  hd.add (((mark_rate h').sub (mark_rate h)).mul hj)

omit M R hc hi [IsProbabilityMeasure P] [IsFiniteMeasure Q] m in
lemma revise_twice (ρ ρ' ρ'' : Ω × Mark → ℝ≥0∞) (D J : Fee Ω) :
    revised ρ' ρ'' (revised ρ ρ' D J) J = revised ρ ρ'' D J := by
  funext q
  unfold revised
  ring

omit M R hc hi [IsProbabilityMeasure P] [IsFiniteMeasure Q] m in
lemma gain_real {q : Ω × Mark} (hs : s < q.2.1) (ht : q.2.1 ≤ σ q.1) (he : 0 ≤ E q) :
    (gainFactor s σ E q).toReal = factor (8/9) (E q) := by
  have h := factor_range (b := 8/9) (by constructor <;> norm_num) he
  rw [gainFactor,ENNReal.toReal_ofReal (exp_pos _).le]
  simp only [effLog,paidUntil,likeJump,after,ite_eq_left hs,ite_eq_left ht,
    Real.exp_log ((by norm_num : (0:ℝ) < 8/9).trans_le h.1)]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.past
#print axioms StableHeat.Growth.Sampling.Quadratic.revise_twice
#print axioms StableHeat.Growth.Sampling.Quadratic.gain_real

