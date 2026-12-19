import checks.ShieldSequence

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

variable (S : Shield Q ℱ T τ X X₀ δ)
include M S

lemma GapModel.protected_ratio : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) (τ w),
    ratioLog X Y r w ∈ Icc (log δ) 0 := by
  filter_upwards [M.both,S.start,S.lower,S.before,M.ratio_up] with w hb hi hl hc hj r hr
  have ht : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans (S.cut.range w).2⟩
  obtain ⟨ε,he,ha,ho⟩ := hb
  obtain ⟨hx,hy,hz⟩ := ha _ ht
  refine ⟨?_,sub_nonpos.mpr (Real.log_le_log (he.trans_le hx) hy)⟩
  have suble {u v : ℝ} (h : v ≤ 0) : u ≤ u - v := by linarith
  by_cases h : δ ≤ X r w
  · exact (Real.log_le_log S.pos h).trans
      (suble (Real.log_nonpos (he.le.trans (hx.trans hy)) hz))
  have hu : r ∈ Ioc (0:ℝ) (τ w) := by
    refine ⟨lt_of_le_of_ne hr.1 ?_,hr.2⟩
    rintro rfl
    exact h hi
  have hv : r ∈ Ioc (0:ℝ) T := ⟨hu.1,ht.2⟩
  have hg := ho r hv
  exact ((Real.log_le_log S.pos (hc r hu)).trans
    (suble (Real.log_nonpos (he.le.trans (hg.1.trans hg.2.1)) hg.2.2))).trans
      (hj r hv)

lemma GapModel.clamped_log : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) (τ w),
    |ratioLog X Y r w| ≤ |log δ| := by
  filter_upwards [M.protected_ratio S] with w hw r hr
  exact abs_le.mpr ⟨(neg_abs_le _).trans (hw _ hr).1,(hw _ hr).2.trans (abs_nonneg _)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.protected_ratio
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.clamped_log

