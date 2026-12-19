import checks.TotalScalePrice

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


open scoped Classical

/-- Use the lower rate V on S and retain the original rate W elsewhere. -/
def omitOn (S : Set ℝ) (V W : SpaceTime) (t : ℝ) := if t ∈ S then V t else W t

structure LocalizedChange (a h C : ℝ) (V W : SpaceTime) : Prop where
  range : a ∈ Ioo (1:ℝ) 2
  scale : 0 < h
  factor : 0 ≤ C
  lower : ∃ c, Linear.Clip V K c
  upper : ∃ c, Linear.Clip W K c
  change : ∀ t > 0, ∀ x, W t x - V t x ∈ Icc 0 (C * scalePrice a h t)

namespace LocalizedChange
variable (H : LocalizedChange a h C V W)
include H

lemma reduced_cost (S : Set ℝ) (ht : 0 < t) (x) :
    W t x - omitOn S V W t x ∈ Icc 0 (removedPrice a h C S t) := by
  by_cases he : t ∈ S
  · simpa [omitOn,he,removedPrice] using H.change t ht x
  simp [omitOn,he,removedPrice]

lemma reduced_clip (hs : MeasurableSet S) : ∃ c, Linear.Clip (omitOn S V W) K c := by
  obtain ⟨c,hc⟩ := H.upper
  obtain ⟨d,hd⟩ := H.lower
  refine ⟨c,Free.kernel,hc.pos,?_,?_,?_⟩
  · have hm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ S} := measurable_fst hs
    have he : uncurry (omitOn S V W) =
        fun z => if z.1 ∈ S then V z.1 z.2 else W z.1 z.2 := by
      ext z
      unfold uncurry omitOn
      split <;> rfl
    rw [he]
    exact Measurable.ite hm hd.meas hc.meas
  · intro t ht x
    unfold omitOn
    split
    · exact hd.nn _ ht _
    exact hc.nn _ ht _
  exact fun _ ht x => (sub_nonneg.mp (H.reduced_cost S ht x).1).trans (hc.cap _ ht x)

lemma reduced_regime (hs : MeasurableSet S) (hp : 0 < s) (ht : s ≤ t) :
    Gap.Regime s t (omitOn S V W) := by
  obtain ⟨c,hc⟩ := H.reduced_clip hs
  exact ⟨hp,ht,hc.rate_on hp _,hc.meas⟩

lemma full_regime (hp : 0 < s) (ht : s ≤ t) : Gap.Regime s t W := by
  obtain ⟨c,hc⟩ := H.upper
  exact ⟨hp,ht,hc.rate_on hp _,hc.meas⟩

end LocalizedChange

end StableHeat.Mix

#print axioms StableHeat.Mix.LocalizedChange.reduced_cost
#print axioms StableHeat.Mix.LocalizedChange.reduced_clip
#print axioms StableHeat.Mix.LocalizedChange.reduced_regime
#print axioms StableHeat.Mix.LocalizedChange.full_regime

