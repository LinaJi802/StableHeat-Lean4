import StableHeat.Picard.Predictable
import StableHeat.Poisson.Continuity

/-! Elementary schedules before choosing a realization of the noise. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

inductive Plan (a : ℝ) (ℱ : Filtration ℝ m) (t : ℝ) : ℝ → Field Ω → Prop
  | zero (s : ℝ) : Plan a ℱ t s (fun _ _ => 0)
  | branch {s : ℝ} {F G : Field Ω} (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[ℱ s] B)
      (hF : Plan a ℱ t s F) (hG : Plan a ℱ t s G) : Plan a ℱ t s (B.piecewise F G)
  | cons {s r : ℝ} {F : Field Ω} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
      {f : Mark → ℝ} (h : Slab a s r f) (tail : Plan a ℱ t r F) :
      Plan a ℱ t s (fun ω p => f p + F ω p)

namespace Plan
lemma early (h : Plan a ℱ t s F) (ω p) (hp : p.1 ≤ s) : F ω p = 0 := by
  induction h with
  | zero => rfl
  | branch B _ _ _ ih ik => by_cases he : ω ∈ B <;> simp [he,ih hp,ik hp]
  | cons _ hr _ hf _ ih =>
    dsimp only
    rw [hf.time p (fun h => h.1.not_ge hp),ih (hp.trans hr),zero_add]

lemma comp (h : Plan a ℱ t s F) {g : ℝ → ℝ} (hg : Continuous g) (hz : g 0 = 0) :
    Plan a ℱ t s (fun ω p => g (F ω p)) := by
  induction h with
  | zero s => simp only [hz]; exact .zero _
  | @branch s F G B _ hB _ _ ih ik =>
    convert branch B hB ih ik using 1
    ext ω p
    by_cases he : ω ∈ B <;> simp [he]
  | @cons s r F hs hr ht f hf tail ih =>
    convert cons hs hr ht (hf.comp hg hz) ih using 1
    ext ω p
    by_cases he : p.1 ≤ r
    · simp [tail.early ω p he,hz]
    · simp [hf.time p (fun h => he h.2),hz]

lemma measurable (h : Plan a ℱ t s F) : Measurable (Function.uncurry F) := by
  induction h with
  | zero => exact measurable_const
  | @branch s F G B _ hB _ _ ih ik =>
    classical
    convert Measurable.ite (measurable_fst (ℱ.le _ _ hB)) ih ik using 1
    ext p; by_cases he : p.1 ∈ B <;> simp [Function.uncurry,he]
    exact Classical.decPred _
  | cons _ _ _ hf _ ih => exact (hf.meas.comp measurable_snd).add ih

lemma int (h : Plan a ℱ t s F) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (Function.uncurry F) (P.prod (intensity a)) := by
  induction h with
  | zero => exact integrable_zero _ _ _
  | @branch s F G B _ hB _ _ ih ik =>
    classical
    convert Integrable.piecewise (measurable_fst (ℱ.le _ _ hB)).nullMeasurableSet
      ih.integrableOn ik.integrableOn using 1
    ext p; by_cases he : p.1 ∈ B <;> simp [Function.uncurry,he]
  | cons _ _ _ hf _ ih => exact (hf.integrable.comp_snd P).add ih

lemma realize (h : Plan a ℱ t s F) (N : Noise a P ℱ) :
    ∃ X V, Elementary N False t s F X V := by
  induction h with
  | zero => exact ⟨_,_,.zero _⟩
  | @branch s F G B _ hB hf hg ih ik =>
    obtain ⟨X,V,h₁⟩ := ih
    obtain ⟨Y,W,h₂⟩ := ik
    exact ⟨_,_,.branch B hB h₁ h₂⟩
  | cons hs hr ht hf _ ih =>
    obtain ⟨X,V,h₁⟩ := ih
    exact ⟨_,_,.cons hs hr ht hf (fun h => h.elim) h₁⟩

end Plan
end StableHeat.Poisson
