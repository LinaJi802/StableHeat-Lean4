import checks.StandardMeasures

noncomputable section
namespace StableHeat.Restart.Skeleton
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Metric
variable {E : Type} [MetricSpace E] {F : ℚ → E} {X : ℝ → E} {t ε : ℝ}

abbrev Box := ℚ × ℚ
def interval (B : Box) : Set ℝ := Ioo (B.1:ℝ) B.2

/-- Inside a small interval the path can make at most one large change.
The interval endpoints and all observations are rational. -/
def control (F : ℚ → E) (ε : ℝ) (B : Box) :=
  ∀ x y z : ℚ, (x:ℝ) ∈ interval B → (z:ℝ) ∈ interval B → x < y → y < z →
    dist (F x) (F y) ≤ ε ∨ dist (F y) (F z) ≤ ε

theorem local_control (hc : IsCadlag X) (he : 0 < ε) (t : ℝ) :
    ∃ B, t ∈ interval B ∧ control (fun r => X r) ε B := by
  obtain ⟨l,hl⟩ := hc.tendsto_nhdsLT t
  obtain ⟨a,ha,hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hl (ball_mem_nhds l (half_pos he)))
  obtain ⟨b,hb,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hc.isRightContinuous t) (ball_mem_nhds (X t) (half_pos he)))
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (show a < t from ha)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < b from hb)
  refine ⟨(p,q),⟨hp',hq⟩,?_⟩
  have h (y) (hy : t ≤ y) (hy' : y < b) : dist (X y) (X t) < ε/2 := by
    rcases hy.eq_or_lt with rfl|hh
    · rw [dist_self]
      exact half_pos he
    exact hv ⟨hh,hy'⟩
  intro x y z hx hz hxy hyz
  have h₁ : (x:ℝ) < y := Rat.cast_lt.mpr hxy
  have h₂ : (y:ℝ) < z := Rat.cast_lt.mpr hyz
  have h₃ := hp.trans (show (p:ℝ) < x from hx.1)
  have h₄ := (show (z:ℝ) < q from hz.2).trans hq'
  rcases lt_or_ge (y:ℝ) t with h₅|h₅
  · have ha' : dist (X x) l < ε/2 := hu ⟨h₃,h₁.trans h₅⟩
    have hb' : dist (X y) l < ε/2 := hu ⟨h₃.trans h₁,h₅⟩
    exact .inl ((dist_triangle_right _ _ l).trans (by linarith))
  · exact .inr ((dist_triangle_right _ _ (X t)).trans
      (by linarith [h _ h₅ (h₂.trans h₄),h _ (h₅.trans h₂.le) h₄]))

end StableHeat.Restart.Skeleton

#print axioms StableHeat.Restart.Skeleton.local_control

