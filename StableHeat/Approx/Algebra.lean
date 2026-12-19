import StableHeat.Approx.Plan

/-! Algebra of elementary schedules. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Slab
namespace Plan

lemma prefix_add (h : Plan a ℱ t s G)
    (ih : ∀ {G}, Plan a ℱ t r G → Plan a ℱ t r (fun ω p => F ω p + G ω p))
    (tail : Plan a ℱ t r F) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t)
    {f : Mark → ℝ} (hf : Slab a s r f) :
    Plan a ℱ t s (fun ω p => f p + F ω p + G ω p) := by
  induction h generalizing f with
  | zero =>
    simp only [add_zero]
    exact .cons hs hr ht hf tail
  | branch B hB _ _ h₁ h₂ =>
    convert branch B hB (h₁ hs hr hf) (h₂ hs hr hf) using 1
    ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
  | @cons s u G h₀ hu hut g hg next hk =>
    rcases le_total r u with he|he
    · obtain ⟨hl,hh⟩ := hg.cut r
      have k := ih (cons (hs.trans hr) he hut hh next)
      convert cons hs hr ht (hf.add hl) k using 1
      ext ω p
      rw [show f p + before r g p + (F ω p + (after r g p + G ω p)) =
        f p + F ω p + ((before r g p + after r g p) + G ω p) by ring,partition]
    · obtain ⟨hl,hh⟩ := hf.cut u
      have k := hk (hs.trans hu) he hh
      convert cons hs hu hut (hl.add hg) k using 1
      ext ω p
      rw [show before u f p + g p + (after u f p + F ω p + G ω p) =
        (before u f p + after u f p) + F ω p + (g p + G ω p) by ring,partition]

theorem add (h : Plan a ℱ t s F) (k : Plan a ℱ t s G) :
    Plan a ℱ t s (fun ω p => F ω p + G ω p) := by
  induction h generalizing G with
  | zero => simpa only [zero_add] using k
  | branch B hB _ _ h₁ h₂ =>
    convert branch B hB (h₁ k) (h₂ k) using 1
    ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
  | cons hs hr ht hf tail ih => exact k.prefix_add (fun e => ih e) tail hs hr ht hf

lemma sub (h : Plan a ℱ t s F) (k : Plan a ℱ t s G) :
    Plan a ℱ t s (fun ω p => F ω p - G ω p) := by
  simp only [sub_eq_add_neg]
  exact h.add (k.comp continuous_neg neg_zero)

lemma extend (h : Plan a ℱ t r F) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    Plan a ℱ t s F := by
  have hz : Slab a s r (fun _ => 0) :=
    ⟨measurable_const,⟨0,by simp⟩,fun _ _ => rfl,by simp⟩
  simpa only [zero_add] using cons hs hr ht hz h

lemma slab (hs : 0 ≤ s) (ht : s ≤ t) {f : Mark → ℝ} (hf : Slab a s t f) :
    Plan a ℱ t s (fun _ => f) := by
  simpa only [add_zero] using (cons hs ht le_rfl hf (zero t) : Plan a ℱ t s _)

lemma realize_comp (h : Plan a ℱ t s F) (N : Noise a P ℱ)
    {g : ℝ → ℝ} (hg : Continuous g) (hz : g 0 = 0) (hn : b → ∀ x, 0 ≤ g x) :
    ∃ X V, Elementary N b t s (fun ω p => g (F ω p)) X V := by
  induction h with
  | zero s => simp only [hz]; exact ⟨_,_,.zero _⟩
  | branch B hB _ _ ih ik =>
    obtain ⟨X,V,h₁⟩ := ih
    obtain ⟨Y,W,h₂⟩ := ik
    refine ⟨B.piecewise X Y,B.piecewise V W,?_⟩
    convert Elementary.branch B hB h₁ h₂ using 1
    ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
  | @cons s r F hs hr ht f hf tail ih =>
    obtain ⟨X,V,h₁⟩ := ih
    refine ⟨fun ω => N.step (fun p => g (f p)) ω + X ω,
      fun ω => action (intensity a) (fun p => g (f p)) + V ω,?_⟩
    convert Elementary.cons hs hr ht (hf.comp hg hz) (fun hb _ => hn hb _) h₁ using 1
    ext ω p; by_cases he : p.1 ≤ r
    · simp [tail.early ω p he,hz]
    · simp [hf.time p (fun h => he h.2),hz]

end Plan
end StableHeat.Poisson
