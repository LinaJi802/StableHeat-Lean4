import checks.TransferPointRule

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

/-- The numerator and the lower transform under the first change of law. -/
structure GapModel (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ)
    (ρ : Ω × Mark → ℝ≥0∞) (X X₀ Y Y₀ : Track Ω) (J K E : Fee Ω) : Prop where
  balance : Balance N Q T ρ
  finite : ∀ q, ρ q ≠ ∞
  gap : Process Q N T ρ X X₀ (revised 1 ρ 0 J) J
  low : Process Q N T ρ Y Y₀ (revised 1 ρ 0 K) K
  mark : MarkReal ℱ E
  bound : ∀ᵐ w ∂Q, ∃ δ > 0, ∀ s ∈ Icc 0 T, δ ≤ X s w ∧ X s w ≤ Y s w ∧ Y s w ≤ 1
  change : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
    updates X₀ Y₀ J K E ρ (w,p)
  off : ∀ᵐ w ∂Q, ∀ s ∈ Ioc 0 T, (∀ p : Mark, p.1 = s → N.N w {p} = 0) →
    X s w = X₀ s w ∧ Y s w = Y₀ s w
  rule : ∀ᵐ q ∂roll Q a 0 T, updates X₀ Y₀ J K E ρ q

def between (δ T : ℝ) (X X₀ Y Y₀ : Track Ω) (w : Ω) :=
  0 < δ ∧
  (∀ s ∈ Icc 0 T, δ ≤ X s w ∧ X s w ≤ Y s w ∧ Y s w ≤ 1) ∧
  (∀ s ∈ Ioc 0 T, δ ≤ X₀ s w ∧ X₀ s w ≤ Y₀ s w ∧ Y₀ s w ≤ 1)

lemma GapModel.both (M : GapModel Q N T ρ X X₀ Y Y₀ J K E) :
    ∀ᵐ w ∂Q, ∃ δ, between δ T X X₀ Y Y₀ w := by
  filter_upwards [M.gap.trace.left,M.low.trace.left,M.bound] with w hx hy hw
  obtain ⟨δ,hd,hb⟩ := hw
  refine ⟨δ,hd,hb,fun s hs => ?_⟩
  have hu : ∀ᶠ r in 𝓝[<] s, δ ≤ X r w ∧ X r w ≤ Y r w ∧ Y r w ≤ 1 :=
    by
      filter_upwards [(past_filter hs) self_mem_nhdsWithin] with r hr
      exact hb r hr
  exact ⟨ge_of_tendsto (hx s hs) (hu.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hx s hs) (hy s hs) (hu.mono fun _ h => h.2.1),
    le_of_tendsto (hy s hs) (hu.mono fun _ h => h.2.2)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.both

