import checks.SqueezeClaims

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

def pastValue (U : Track Ω) (q : Ω × Mark) := U q.2.1 q.1

def Earlier (ℱ : Filtration ℝ m) (U : Track Ω) :=
  Measurable[pred ℱ] (fun q : ℝ × Ω => U q.1 q.2)

/-- Bounded adapted paths with a specified predictable left limit.
There is no requirement on the value of this version at time zero. -/
structure Trace (Q : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ)
    (X X₀ : Track Ω) : Prop where
  bound : ∃ B : ℝ, ∀ᵐ w ∂Q, ∀ t ∈ Icc (0:ℝ) T, |X t w| ≤ B
  read : ∀ t ∈ Icc (0:ℝ) T, Measurable[ℱ t] (X t)
  past : Earlier ℱ X₀
  right : ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) T,
    Tendsto (fun t => X t w) (𝓝[Icc s T] s) (𝓝 (X s w))
  left : ∀ᵐ w ∂Q, ∀ s ∈ Ioc (0:ℝ) T,
    Tendsto (fun t => X t w) (𝓝[<] s) (𝓝 (X₀ s w))

structure Changes (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ)
    (X X₀ : Track Ω) (J : Fee Ω) : Prop where
  mark : MarkReal ℱ J
  jumps : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
    X p.1 w - X₀ p.1 w = J (w,p)

lemma Earlier.mark (h : Earlier ℱ X₀) : MarkReal ℱ (pastValue X₀) :=
  MarkReal.from_past h

namespace Trace

lemma weight (h : Trace Q ℱ T X X₀) (ht : t ∈ Icc (0:ℝ) T) :
    Weight ℱ Q t (X t) := by
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨h.read t ht,B,hB.mono fun _ hw => hw _ ht⟩

lemma old_bound (h : Trace Q ℱ T X X₀) :
    ∃ B : ℝ, ∀ᵐ w ∂Q, ∀ t ∈ Ioc (0:ℝ) T, |X₀ t w| ≤ B := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨B,?_⟩
  filter_upwards [hB,h.left] with w hw hh t ht
  refine le_of_tendsto (hh t ht).abs ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht.1)]
    with r hr he
  exact hw r ⟨he,(show r < t from hr).le.trans ht.2⟩

lemma carry (h : Trace Q ℱ T X X₀) (hs : 0 ≤ s) (ht : t ≤ T)
    (hi : Integrable G (roll Q a s t)) :
    Integrable (fun q => pastValue X₀ q * G q) (roll Q a s t) := by
  obtain ⟨B,hB⟩ := h.old_bound
  apply hi.bdd_mul (c := B) h.past.mark.meas.aestronglyMeasurable
  filter_upwards [roll_time Q a s t,roll_event hB a s t] with q hq hw
  rw [Real.norm_eq_abs]
  exact hw _ (Ioc_subset_Ioc hs ht hq)

end Trace

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.old_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.carry

