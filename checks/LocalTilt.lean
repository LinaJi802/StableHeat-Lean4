import checks.LikelihoodSides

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


def localTilt (Q : Measure Ω) (N : Noise a P ℱ) (T s : ℝ) (σ : Ω → ℝ)
    (X Y : Track Ω) (E : Fee Ω) := Q.withDensity (high (rawLike N s σ X Y E) T)

def gainFactor (s : ℝ) (σ : Ω → ℝ) (E : Fee Ω) (q : Ω × Mark) :=
  ENNReal.ofReal (exp (effLog s σ E q))

lemma gain_test (ht : Cutoff ℱ T σ) (hm : MarkReal ℱ E) (s : ℝ) :
    MarkTest ℱ (gainFactor s σ E) :=
  ((ht.mark (like_mark hm s)).unary Real.measurable_exp).ofReal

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

lemma GapModel.like_pos : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, 0 ≤ Lᶜ r w := by
  filter_upwards [M.version R hc hi] with w hw r hr
  rw [hw _ hr]
  exact (exp_pos _).le

lemma GapModel.history : PastLaw Q Hʳ ℱ T (high Lᶜ) := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨R.cut.time,le_rfl⟩
  have he : high Lʳ T =ᵐ[Q] high Lᶜ T := by
    filter_upwards [M.version R hc hi] with w hw
    rw [high,high,hw T ht]
  rw [localTilt,withDensity_congr_ae he]
  exact (M.likelihood R hc hi).history R.cut.time (M.like_pos R hc hi)

theorem GapModel.shift : Shift Q Hʳ N T ρ (β₁ * ρ) Lᶜ Lᵖ Iᶜ := by
  have hl := M.likelihood R hc hi
  apply Shift.of_ratio M.balance (M.history R hc hi) hl (gain_test R.cut M.mark s)
    (fun _ => ENNReal.ofReal_ne_top) (M.like_pos R hc hi) (M.like_intensity R hc hi)
  filter_upwards [hl.points.jumps] with w hw p hp hn
  have hh := hw p hp hn
  simp only [multiplicative,pastValue] at hh
  rw [gainFactor,ENNReal.toReal_ofReal (exp_pos _).le]
  linarith only [hh]

omit [IsFiniteMeasure Q] in
theorem GapModel.local_prob [IsProbabilityMeasure Q] : IsProbabilityMeasure Hʳ :=
  history_prob (M.history R hc hi) (M.like_one R hc hi)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.history
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.shift
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.local_prob

