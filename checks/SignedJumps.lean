import checks.SignedSides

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

lemma level_empty {ν : Measure Mark} (hh : SimpleMarks ν) (hn : ∀ p : Mark, p.1 = r → ν {p} = 0) :
    ν (Cloud.level r) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hh] with p hp he
  exact one_ne_zero (hp.2.1.symm.trans (hn p he))

lemma like_mark (he : MarkReal ℱ E) (s) : MarkReal ℱ (likeJump s E) := by
  apply after_mark
  apply he.unary (f := fun x => log (factor (8/9) x))
  unfold factor
  fun_prop

variable [IsProbabilityMeasure P]
include M

lemma GapModel.signed_changes (s : ℝ) :
    Changes Q N T (signedLog N s X Y E) (previousLog N s X X₀ Y Y₀ E) (likeJump s E) := by
  refine ⟨like_mark M.mark s,?_⟩
  filter_upwards [M.change,M.ratio_jump,M.correction_finite s,M.balance.ac.ae_le N.simple_marks]
    with w hh hj hc h₀ p hp hn
  have hi := hc.single h₀ hp hn
  unfold signedLog previousLog likeJump after
  unfold corrJump after at hi
  by_cases hs : s < p.1
  · simp only [ite_eq_left hs,min_eq_right hs.le] at hi ⊢
    rw [← correction_jump (Update.nn (hh p hp hn)),← hj p hp hn]
    unfold corrJump after
    linarith only [hi]
  · simp only [ite_eq_right hs,min_eq_left (le_of_not_gt hs),sub_self,mul_zero,zero_add] at hi ⊢
    exact hi

lemma GapModel.signed_down (s : ℝ) : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T,
    signedLog N s X Y E r w ≤ previousLog N s X X₀ Y Y₀ E r w := by
  filter_upwards [M.change,(M.signed_changes s).jumps,M.correction_finite s,
    M.balance.ac.ae_le N.simple_marks,M.off] with w hh hj hc h₀ ho r hr
  by_cases hn : ∀ p : Mark, p.1 = r → N.N w {p} = 0
  · obtain ⟨hx,hy⟩ := ho r hr hn
    have hk : ratioLog X Y r w = ratioLog X₀ Y₀ r w := by simp [ratioLog,hx,hy]
    unfold signedLog previousLog
    rw [hc.noPoint hr (level_empty h₀ hn),hk]
    split
    · rename_i h
      rw [min_eq_right h.le]
    · rename_i h
      rw [min_eq_left (le_of_not_gt h),hk]
  push Not at hn
  obtain ⟨p,rfl,hp⟩ := hn
  apply sub_nonpos.mp
  rw [hj p hr hp]
  unfold likeJump after
  split
  · have hm := factor_range (b := 8/9) (by constructor <;> norm_num) (Update.nn (hh p hr hp))
    exact Real.log_nonpos ((by norm_num : (0:ℝ) ≤ 8/9).trans hm.1) hm.2
  exact le_rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signed_changes
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signed_down

