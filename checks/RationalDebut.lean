import checks.ClockedPaths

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


variable {U : Ω → ℝ} {𝒜 : ℚ → Set Ω}

def dates (T : ℝ) (𝒜 : ℚ → Set Ω) (w : Ω) :=
  {r : ℝ | r = T ∨ ∃ q : ℚ, r = q ∧ r ∈ Ioc (0:ℝ) T ∧ w ∈ 𝒜 q}

def debutOn (T : ℝ) (𝒜 : ℚ → Set Ω) (w : Ω) := sInf (dates T 𝒜 w)

omit m in
lemma dates_lo (h : 0 ≤ T) (𝒜 : ℚ → Set Ω) (w : Ω) :
    0 ∈ lowerBounds (dates T 𝒜 w) := by
  rintro r (rfl|⟨_,_,hr,_⟩)
  · exact h
  exact hr.1.le

omit m in
lemma debut_lt (h : 0 ≤ T) (𝒜 : ℚ → Set Ω) (r : ℝ) :
    {w | debutOn T 𝒜 w < r} =
      {_w | T < r} ∪ ⋃ q : ℚ, ⋃ (_ : (q:ℝ) ∈ Ioc 0 T ∧ (q:ℝ) < r), 𝒜 q := by
  ext w
  have hn : T ∈ dates T 𝒜 w := Or.inl rfl
  simp only [mem_ofPred_eq,mem_union,mem_iUnion]
  constructor
  · intro hv
    obtain ⟨x,hx,hl⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem hn) hv
    rcases hx with rfl|⟨q,rfl,hq,hy⟩
    · exact Or.inl hl
    exact Or.inr ⟨q,⟨hq,hl⟩,hy⟩
  · have hi : BddBelow (dates T 𝒜 w) := ⟨0,dates_lo h 𝒜 w⟩
    rintro (hr|⟨q,⟨hq,hl⟩,hy⟩)
    · exact lt_of_le_of_lt (csInf_le hi hn) hr
    exact lt_of_le_of_lt (csInf_le hi (show (q:ℝ) ∈ dates T 𝒜 w from Or.inr ⟨q,rfl,hq,hy⟩)) hl

lemma debut_stop [ℱ.IsRightContinuous] (h : 0 ≤ T)
    (ha : ∀ r : ℚ, (r:ℝ) ∈ Ioc (0:ℝ) T → MeasurableSet[ℱ r] (𝒜 r)) :
    Cutoff ℱ T (debutOn T 𝒜) := by
  refine ⟨h,fun w => ?_,?_⟩
  · have hn : T ∈ dates T 𝒜 w := Or.inl rfl
    exact ⟨le_csInf (Set.nonempty_of_mem hn) (dates_lo h 𝒜 w),csInf_le ⟨0,dates_lo h 𝒜 w⟩ hn⟩
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  simp only [WithTop.coe_lt_coe,debut_lt h]
  refine MeasurableSet.union (by simp) (MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun hq => ?_)
  exact ℱ.mono hq.2.le _ (ha _ hq.1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.debut_lt
#print axioms StableHeat.Growth.Sampling.Quadratic.debut_stop

