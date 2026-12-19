import checks.SiteSignature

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


lemma path_down {w : Ω} (hc : FiniteTotal N (corrJump s E) T w) (h₀ : SimpleMarks (N.N w))
    (ho : ∀ r ∈ Ioc (0:ℝ) T, (∀ p : Mark, p.1 = r → N.N w {p} = 0) →
      ratioLog X Y r w = ratioLog X₀ Y₀ r w)
    (hj : ∀ p : Mark, p.1 ∈ Ioc (0:ℝ) T → N.N w {p} ≠ 0 → 0 ≤ E (w,p) ∧
      ratioLog X Y p.1 w - ratioLog X₀ Y₀ p.1 w = log (1+E (w,p)))
    (r) (hr : r ∈ Ioc (0:ℝ) T) :
    signedLog N s X Y E r w ≤ previousLog N s X X₀ Y Y₀ E r w := by
  by_cases hn : ∀ p : Mark, p.1 = r → N.N w {p} = 0
  · have hk := ho r hr hn
    unfold signedLog previousLog
    rw [hc.noPoint hr (level_empty h₀ hn),hk]
    split
    · rename_i h
      rw [min_eq_right h.le]
    · rename_i h
      rw [min_eq_left (le_of_not_gt h),hk]
  push Not at hn
  obtain ⟨p,rfl,hp⟩ := hn
  obtain ⟨hg,hf⟩ := hj p hr hp
  have hi := hc.single h₀ hr hp
  apply sub_nonpos.mp
  unfold signedLog previousLog
  unfold corrJump after at hi
  unfold corrJump after
  by_cases hs : s < p.1
  · simp only [ite_eq_left hs,min_eq_right hs.le] at hi ⊢
    have hm := factor_range (b := 8/9) (by constructor <;> norm_num) hg
    have hu := Real.log_nonpos ((by norm_num : (0:ℝ) ≤ 8/9).trans hm.1) hm.2
    rw [← correction_jump hg,← hf] at hu
    linarith only [hu,hi]
  · simp only [ite_eq_right hs,min_eq_left (le_of_not_gt hs),sub_self,mul_zero,zero_add] at hi ⊢
    exact hi.le

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.path_down

