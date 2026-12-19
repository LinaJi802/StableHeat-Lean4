import StableHeat.Poisson.Conditional

/-!
# Elementary predictable integrals

The constructors implement a finite partition into time slabs, with
branching according to past events. The graph records the integrand,
the integral and the integral of κ of its absolute value.
-/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a : ℝ}

abbrev Field (Ω : Type*) := Ω → Mark → ℝ

inductive Elementary (N : Noise a P ℱ) (positive : Prop) (t : ℝ) :
    ℝ → Field Ω → (Ω → ℝ) → (Ω → ℝ) → Prop
  | zero (s : ℝ) : Elementary N positive t s (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
  | branch {s : ℝ} {F G : Field Ω} {X Y V W : Ω → ℝ} (B : Set Ω)
      [dec : DecidablePred (· ∈ B)] (hB : MeasurableSet[ℱ s] B)
      (hF : Elementary N positive t s F X V) (hG : Elementary N positive t s G Y W) :
      Elementary N positive t s (B.piecewise F G) (B.piecewise X Y) (B.piecewise V W)
  | cons {s r : ℝ} {F : Field Ω} {X V : Ω → ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
      {f : Mark → ℝ} (h : Slab a s r f) (hn : positive → ∀ p, 0 ≤ f p)
      (tail : Elementary N positive t r F X V) :
      Elementary N positive t s (fun ω p => f p + F ω p) (fun ω => N.step f ω + X ω)
        (fun ω => action (intensity a) f + V ω)

namespace Elementary
variable {N : Noise a P ℱ} {positive : Prop} {s t : ℝ} {F : Field Ω} {X V : Ω → ℝ}
  (h : Elementary N positive t s F X V)

lemma properties (h : Elementary N positive t s F X V) (ω : Ω) :
    (∀ p, p.1 ≤ s → F ω p = 0) ∧ (positive → ∀ p, 0 ≤ F ω p) ∧
    Integrable (fun p => κ |F ω p|) (intensity a) ∧ action (intensity a) (F ω) = V ω := by
  induction h with
  | zero => simp [action]
  | branch B hB _ _ ih ik =>
    by_cases hh : ω ∈ B
    · simpa only [piecewise_eq_of_mem _ _ _ hh] using ih
    · simpa only [piecewise_eq_of_notMem _ _ _ hh] using ik
  | @cons s r F X V hs hsr hrt f hf hn tail ih =>
    have e : (fun p => κ |f p + F ω p|) = (fun p => κ |f p|)+(fun p => κ |F ω p|) := by
      ext p
      by_cases hp : p.1 ≤ r
      · simp [ih.1 p hp]
      · simp [hf.time p (fun h => hp h.2)]
    dsimp only
    refine ⟨fun p hp => ?_, fun hpos p => add_nonneg (hn hpos p) (ih.2.1 hpos p),?_,?_⟩
    · rw [hf.time p (fun h => h.1.not_ge hp),ih.1 _ (hp.trans hsr),add_zero]
    · rw [e]; exact hf.cost.add ih.2.2.1
    · unfold action
      rw [e,integral_add' hf.cost ih.2.2.1, ← ih.2.2.2]
      rfl

lemma nn (h : Elementary N positive t s F X V) (ω : Ω) : 0 ≤ V ω :=
  (h.properties ω).2.2.2 ▸ action_nn _ _

lemma measurable (h : Elementary N positive t s F X V) : Measurable V := by
  induction h with
  | zero => exact measurable_const
  | branch _ hB _ _ ih ik => exact ih.piecewise (ℱ.le _ _ hB) ik
  | cons _ _ _ _ _ _ ih => exact measurable_const.add ih

variable [IsProbabilityMeasure P]

theorem centered (h : Elementary N positive t s F X V) :
    Integrable X P ∧ ∀ A, MeasurableSet[ℱ s] A → (∫ ω in A, X ω ∂P) = 0 := by
  induction h with
  | zero => simp
  | branch B hB _ _ ih ik =>
    have hb := ℱ.le _ _ hB
    refine ⟨Integrable.piecewise hb.nullMeasurableSet ih.1.integrableOn ik.1.integrableOn,
      fun A hA => ?_⟩
    rw [split_event hb ih.1 ik.1,ih.2 _ (hA.inter hB),ik.2 _ (hA.diff hB),add_zero]
  | cons hs hsr _ hf _ _ ih =>
    have hi := N.step_integrable hs hsr hf
    refine ⟨hi.add ih.1,fun A hA => ?_⟩
    rw [integral_add hi.integrableOn ih.1.integrableOn,N.step_centered hs hsr hf hA,
      ih.2 _ (ℱ.mono hsr _ hA),add_zero]

end Elementary
end StableHeat.Poisson
