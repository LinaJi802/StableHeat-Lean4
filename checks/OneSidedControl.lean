import checks.RegularSkeleton

noncomputable section
namespace StableHeat.Restart.Skeleton
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Metric
variable {E : Type} [MetricSpace E] {F : ℚ → E} {X : ℝ → E} {t ε : ℝ}

lemma before {B : Box} (hb : t ∈ interval B) (hf : control F (ε/3) B)
    (he : 0 < ε) :
    ∃ b > t, ∀ x y : ℚ, (x:ℝ) ∈ Ioo t b → (y:ℝ) ∈ Ioo t b → dist (F x) (F y) < ε := by
  by_cases h : ∃ x y : ℚ, (x:ℝ) ∈ Ioo t B.2 ∧ (y:ℝ) ∈ Ioo t B.2 ∧ x < y ∧
      ε/3 < dist (F x) (F y)
  · obtain ⟨p,q,hp,hq,h₁,h₂⟩ := h
    have hh (x : ℚ) (hx : (x:ℝ) ∈ Ioo t p) : dist (F x) (F p) ≤ ε/3 :=
      (hf x p q ⟨hb.1.trans hx.1,hx.2.trans hp.2⟩ ⟨hb.1.trans hq.1,hq.2⟩
        (Rat.cast_lt.mp hx.2) h₁).resolve_right h₂.not_ge
    exact ⟨p,hp.1,fun x y hx hy =>
      (dist_triangle_right _ _ (F p)).trans_lt (by linarith [hh x hx,hh y hy])⟩
  refine ⟨B.2,hb.2,fun x y hx hy => ?_⟩
  rcases lt_trichotomy x y with h₁|rfl|h₁
  · exact lt_of_le_of_lt (le_of_not_gt (fun h₂ => h ⟨x,y,hx,hy,h₁,h₂⟩)) (by linarith)
  · simpa only [dist_self]
  rw [dist_comm]
  exact lt_of_le_of_lt (le_of_not_gt (fun h₂ => h ⟨y,x,hy,hx,h₁,h₂⟩)) (by linarith)

lemma after {B : Box} (hb : t ∈ interval B) (hf : control F (ε/3) B)
    (he : 0 < ε) :
    ∃ b < t, ∀ x y : ℚ, (x:ℝ) ∈ Ioo b t → (y:ℝ) ∈ Ioo b t → dist (F x) (F y) < ε := by
  by_cases h : ∃ x y : ℚ, (x:ℝ) ∈ Ioo (B.1:ℝ) t ∧ (y:ℝ) ∈ Ioo (B.1:ℝ) t ∧ x < y ∧
      ε/3 < dist (F x) (F y)
  · obtain ⟨p,q,hp,hq,h₁,h₂⟩ := h
    have hh (x : ℚ) (hx : (x:ℝ) ∈ Ioo (q:ℝ) t) : dist (F q) (F x) ≤ ε/3 :=
      (hf p q x ⟨hp.1,hp.2.trans hb.2⟩ ⟨hq.1.trans hx.1,hx.2.trans hb.2⟩
        h₁ (Rat.cast_lt.mp hx.1)).resolve_left h₂.not_ge
    exact ⟨q,hq.2,fun x y hx hy =>
      (dist_triangle_left _ _ (F q)).trans_lt (by linarith [hh x hx,hh y hy])⟩
  refine ⟨B.1,hb.1,fun x y hx hy => ?_⟩
  rcases lt_trichotomy x y with h₁|rfl|h₁
  · exact lt_of_le_of_lt (le_of_not_gt (fun h₂ => h ⟨x,y,hx,hy,h₁,h₂⟩)) (by linarith)
  · simpa only [dist_self]
  rw [dist_comm]
  exact lt_of_le_of_lt (le_of_not_gt (fun h₂ => h ⟨y,x,hy,hx,h₁,h₂⟩)) (by linarith)

end StableHeat.Restart.Skeleton

#print axioms StableHeat.Restart.Skeleton.before
#print axioms StableHeat.Restart.Skeleton.after

