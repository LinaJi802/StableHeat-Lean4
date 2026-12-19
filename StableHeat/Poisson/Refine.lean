import StableHeat.Poisson.Split

/-!
# Common refinement

A pair of predictable integrals can use different partitions, different
events in the past and different stopping times. The refinement below
uses the very same random measure for both of them.
-/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Slab
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s r t : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y V W : Ω → ℝ} {b : Prop}

def Simple (N : Noise a P ℱ) (b : Prop) (t s : ℝ) (F : Field Ω) (X : Ω → ℝ) :=
  ∃ Y V, Elementary N b t s F Y V ∧ Y =ᵐ[P] X

lemma Elementary.simple (h : Elementary N b t s F X V) : Simple N b t s F X :=
  ⟨_,_,h,.rfl⟩

namespace Simple

lemma congr (h : Simple N b t s F X) (he : F = G) (hx : X =ᵐ[P] Y) :
    Simple N b t s G Y := by
  obtain ⟨_,_,h,he'⟩ := h
  exact ⟨_,_,he ▸ h,he'.trans hx⟩

lemma branch (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[ℱ s] B)
    (h : Simple N b t s F X) (k : Simple N b t s G Y) :
    Simple N b t s (B.piecewise F G) (B.piecewise X Y) := by
  obtain ⟨X',_,h,h'⟩ := h
  obtain ⟨Y',_,k,k'⟩ := k
  refine ⟨_,_,.branch B hB h k,?_⟩
  filter_upwards [h',k'] with ω he hf
  by_cases hh : ω ∈ B <;> simp [hh,he,hf]

lemma cons (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    {f : Mark → ℝ} (hf : Slab a s r f) (hn : b → ∀ p, 0 ≤ f p)
    (h : Simple N b t r F X) :
    Simple N b t s (fun ω p => f p + F ω p) (fun ω => N.step f ω + X ω) := by
  obtain ⟨_,_,h,hh⟩ := h
  refine ⟨_,_,.cons hs hsr hrt hf hn h,?_⟩
  filter_upwards [hh] with ω he
  exact congrArg _ he

end Simple

namespace Elementary

/-- Prefix one summand by a deterministic slab. We cut whichever of the
first two slabs reaches farther into the future. -/
lemma prefix_add (h : Elementary N b t s G Y W)
    (ih : ∀ {G Y W}, Elementary N b t r G Y W →
      Simple N b t r (fun ω p => F ω p + G ω p) (fun ω => X ω + Y ω))
    (tail : Elementary N b t r F X V)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t)
    {f : Mark → ℝ} (hf : Slab a s r f) (hn : b → ∀ p, 0 ≤ f p) :
    Simple N b t s (fun ω p => f p + F ω p + G ω p)
      (fun ω => N.step f ω + X ω + Y ω) := by
  induction h generalizing f with
  | zero =>
    simp only [add_zero]
    exact (.cons hs hr ht hf hn tail.simple)
  | branch B hB _ _ h₁ h₂ =>
    refine (Simple.branch B hB (h₁ hs hr hf hn) (h₂ hs hr hf hn)).congr ?_ ?_
    · ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
    · exact ae_of_all _ fun ω => by by_cases hw : ω ∈ B <;> simp [hw]
  | @cons s u G Y W h₀ hu hut g hg hgn next hk =>
    rcases le_total r u with he|he
    · obtain ⟨hl,hh⟩ := hg.cut r
      have k := ih (cons (hs.trans hr) he hut hh (fun hb => after_nn _ (hgn hb)) next)
      refine (Simple.cons hs hr ht (hf.add hl)
        (fun hb p => add_nonneg (hn hb p) (before_nn _ (hgn hb) p)) k).congr ?_ ?_
      · ext ω p
        rw [show f p + before r g p + (F ω p + (after r g p + G ω p)) =
          f p + F ω p + ((before r g p + after r g p) + G ω p) by ring,partition]
      · filter_upwards [N.step_add hs hr hf hl,N.step_split hs hr he hg] with ω h₁ h₂
        rw [h₁,← h₂]; ring
    · obtain ⟨hl,hh⟩ := hf.cut u
      have k := hk (hs.trans hu) he hh (fun hb => after_nn _ (hn hb))
      refine (Simple.cons hs hu hut (hl.add hg)
        (fun hb p => add_nonneg (before_nn _ (hn hb) p) (hgn hb p)) k).congr ?_ ?_
      · ext ω p
        rw [show before u f p + g p + (after u f p + F ω p + G ω p) =
          (before u f p + after u f p) + F ω p + (g p + G ω p) by ring,partition]
      · filter_upwards [N.step_add hs hu hl hg,N.step_split hs hu he hf] with ω h₁ h₂
        rw [h₁,← h₂]; ring

theorem add (h : Elementary N b t s F X V) (k : Elementary N b t s G Y W) :
    Simple N b t s (fun ω p => F ω p + G ω p) (fun ω => X ω + Y ω) := by
  induction h generalizing G Y W with
  | zero => simpa only [zero_add] using k.simple
  | branch B hB _ _ h₁ h₂ =>
    refine (Simple.branch B hB (h₁ k) (h₂ k)).congr ?_ ?_
    · ext ω p; by_cases hw : ω ∈ B <;> simp [hw]
    · exact ae_of_all _ fun ω => by by_cases hw : ω ∈ B <;> simp [hw]
  | cons hs hr ht hf hn tail ih => exact k.prefix_add (fun e => ih e) tail hs hr ht hf hn

end Elementary
end StableHeat.Poisson
