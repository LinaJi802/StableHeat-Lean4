import checks.SignedJumps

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


lemma Cutoff.take (hs : Cutoff ℱ T σ) (ht : Cutoff ℱ T τ) :
    Cutoff ℱ T (fun w => min (σ w) (τ w)) := by
  refine ⟨hs.time,fun w => ⟨le_min (hs.range w).1 (ht.range w).1,
    (min_le_left _ _).trans (hs.range w).2⟩,?_⟩
  intro r
  simp only [WithTop.coe_le_coe,min_le_iff,Set.ofPred_or]
  exact (hs.le r).union (ht.le r)

def guardSet (T δ : ℝ) (X : Track Ω) (w : Ω) :=
  {r : ℝ | r = T ∨ ∃ q : ℚ, r = q ∧ r ∈ Icc (0:ℝ) T ∧ X r w < δ}

def guardCut (T δ : ℝ) (X : Track Ω) (w : Ω) := sInf (guardSet T δ X w)

omit m in
lemma guard_bdd (h : 0 ≤ T) (δ : ℝ) (X : Track Ω) (w : Ω) :
    0 ∈ lowerBounds (guardSet T δ X w) := by
  rintro r (rfl|⟨_,_,hr,_⟩)
  · exact h
  exact hr.1

omit m in
lemma guard_lt (h : 0 ≤ T) (δ : ℝ) (X : Track Ω) (r : ℝ) :
    {w | guardCut T δ X w < r} =
      {_w | T < r} ∪ ⋃ q : ℚ, ⋃ (_ : (q:ℝ) ∈ Icc 0 T ∧ (q:ℝ) < r), {w | X q w < δ} := by
  ext w
  have hn : T ∈ guardSet T δ X w := Or.inl rfl
  simp only [mem_ofPred_eq,mem_union,mem_iUnion]
  constructor
  · intro hv
    obtain ⟨x,hx,hl⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem hn) hv
    rcases hx with rfl|⟨q,rfl,hq,hy⟩
    · exact Or.inl hl
    exact Or.inr ⟨q,⟨hq,hl⟩,hy⟩
  · have hi : BddBelow (guardSet T δ X w) := ⟨0,guard_bdd h δ X w⟩
    rintro (hr|⟨q,⟨hq,hl⟩,hy⟩)
    · exact lt_of_le_of_lt (csInf_le hi hn) hr
    exact lt_of_le_of_lt (csInf_le hi (show (q:ℝ) ∈ guardSet T δ X w from
      Or.inr ⟨q,rfl,hq,hy⟩)) hl

lemma guard_stop [ℱ.IsRightContinuous] (h : 0 ≤ T) (δ : ℝ)
    (ha : ∀ r ∈ Icc (0:ℝ) T, Measurable[ℱ r] (X r)) :
    Cutoff ℱ T (guardCut T δ X) := by
  refine ⟨h,fun w => ?_,?_⟩
  · have hn : T ∈ guardSet T δ X w := Or.inl rfl
    exact ⟨le_csInf (Set.nonempty_of_mem hn) (guard_bdd h δ X w),
      csInf_le ⟨0,guard_bdd h δ X w⟩ hn⟩
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  simp only [WithTop.coe_lt_coe,guard_lt h]
  refine MeasurableSet.union (by simp) (MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun hq => ?_)
  exact ((ha _ hq.1).mono (ℱ.mono hq.2.le) le_rfl) measurableSet_Iio

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Cutoff.take
#print axioms StableHeat.Growth.Sampling.Quadratic.guard_stop

