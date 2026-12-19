import checks.MartingaleHistory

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

lemma GapModel.like_left : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T,
    Lᵖ r w = if σ w < r then Lᶜ r w else exp (previousLog N s X X₀ Y Y₀ E r w) := by
  filter_upwards [(M.likelihood R hc hi).trace.left,M.signed_left s,M.version R hc hi]
    with w hl hh hw r hr
  apply tendsto_nhds_unique (hl _ hr)
  split
  next h =>
    rw [hw r (Ioc_subset_Icc_self hr),rawLike,min_eq_right h.le]
    apply tendsto_const_nhds.congr'
    filter_upwards [(past_filter hr) self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht ht'
    rw [hw _ ht,rawLike,min_eq_right (le_of_lt ht')]
  next h =>
    apply ((hh _ hr).rexp).congr'
    filter_upwards [(past_filter hr) self_mem_nhdsWithin,self_mem_nhdsWithin] with t ht ht'
    rw [hw _ ht,rawLike,min_eq_left ((le_of_lt ht').trans (le_of_not_gt h))]

omit R hc hi [IsFiniteMeasure Q] in
lemma GapModel.signed_intensity (s) : ∀ᵐ w ∂Q, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 T →
    signedLog N s X Y E p.1 w = previousLog N s X X₀ Y Y₀ E p.1 w := by
  filter_upwards [M.off,M.balance.ac.ae_le (no_mark N),M.balance.ac.ae_le N.simple_marks,
    M.correction_finite s] with w ho he h₀ hc
  refine from_time (R₁ := fun r => signedLog N s X Y E r w = previousLog N s X X₀ Y Y₀ E r w) ?_ (le_refl T) a
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with r hn hr
  obtain ⟨hx,hy⟩ := ho _ hr hn
  have hk : ratioLog X Y r w = ratioLog X₀ Y₀ r w := by simp [ratioLog,hx,hy]
  unfold signedLog previousLog
  rw [hc.noPoint hr (level_empty h₀ hn),hk]
  split
  · rename_i h
    rw [min_eq_right h.le]
  · rename_i h
    rw [min_eq_left (le_of_not_gt h),hk]

lemma GapModel.like_intensity : ∀ᵐ w ∂Q, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 T → Lᶜ p.1 w = Lᵖ p.1 w := by
  filter_upwards [M.like_left R hc hi,M.version R hc hi,M.signed_intensity s] with w hl hw he
  filter_upwards [he] with p hp ht
  rw [hl _ ht]
  split
  · rfl
  next h =>
    rw [hw _ (Ioc_subset_Icc_self ht),rawLike,min_eq_left (le_of_not_gt h),hp ht]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_left
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.like_intensity

