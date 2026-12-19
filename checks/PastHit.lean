import checks.HitOnGrid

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

variable {σ τ : Ω → ℝ}
open Joint

variable (hc : Cutoff ℱ T τ) (hx : Trace Q ℱ T X X₀)

def heldAt (T : ℝ) (τ : Ω → ℝ) (X U : Track Ω) (s : ℝ) (w : Ω) :=
  if τ w < s then hit T τ X w else U s w

abbrev held (T : ℝ) (τ : Ω → ℝ) (X : Track Ω) := heldAt T τ X X

include hc hx

lemma held_eq : ∀ᵐ w ∂Q, ∀ s : ℝ, held T τ X s w = X (min s (τ w)) w := by
  filter_upwards [hit_eq hc hx] with w hw s
  unfold held heldAt
  split
  next h => rwa [min_eq_right h.le]
  next h => rw [min_eq_left (not_lt.mp h)]

lemma held_read (hs : s ∈ Icc (0:ℝ) T) : Measurable[ℱ s] (held T τ X s) := by
  have he : held T τ X s = fun w =>
      if τ w < s then (if τ w < s then hit T τ X w else 0) else X s w := by
    funext w
    by_cases h : τ w < s <;> simp [held,heldAt,h]
  rw [he]
  exact Measurable.ite (hc.lt s) (hit_known hc hx s) (hx.read _ hs)

lemma held_past : Earlier ℱ (heldAt T τ X X₀) := by
  let _ := pred ℱ
  intro A hA
  have he : (fun q : ℝ × Ω => heldAt T τ X X₀ q.1 q.2) ⁻¹' A =
      ({q | q.1 ≤ τ q.2} ∩ (fun q : ℝ × Ω => X₀ q.1 q.2) ⁻¹' A) ∪
      ⋃ b : ℚ, Ioi (b : ℝ) ×ˢ ({w | τ w < b} ∩
        (fun w => if τ w < b then hit T τ X w else 0) ⁻¹' A) := by
    ext ⟨r,w⟩
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_ofPred_eq,mem_iUnion,mem_prod,
      mem_Ioi,heldAt]
    constructor
    · split
      next hr =>
        obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hr
        exact fun h => Or.inr ⟨b,hb',hb,by rwa [ite_eq_left hb]⟩
      next hr => exact fun h => Or.inl ⟨not_lt.mp hr,h⟩
    · rintro (⟨hr,h⟩ | ⟨b,hb,hb',h⟩)
      · rwa [ite_eq_right (not_lt.mpr hr)]
      · rw [ite_eq_left hb'] at h
        rwa [ite_eq_left (hb'.trans hb)]
  rw [he]
  refine (hc.predictable.inter (hx.past hA)).union (MeasurableSet.iUnion ?_)
  intro b
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨b,_,(hc.lt b).inter (hit_known hc hx b hA),rfl⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.held_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.held_read
#print axioms StableHeat.Growth.Sampling.Quadratic.held_past

