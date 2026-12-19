import StableHeat.Poisson.Integral

/-! A deterministic time cut preserves both the slab and its Poisson increment. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real
open scoped ENNReal
variable {a s t r : ℝ} {f g : Mark → ℝ}

namespace Slab

lemma add (h : Slab a s t f) (k : Slab a s t g) :
    Slab a s t (fun p => f p + g p) := by
  obtain ⟨C,hC⟩ := h.size
  obtain ⟨D,hD⟩ := k.size
  refine ⟨h.meas.add k.meas, ⟨C+D,fun p => (abs_add_le _ _).trans
    (add_le_add (hC p) (hD p))⟩,fun p hp => by rw [h.time p hp,k.time p hp,add_zero],?_⟩
  apply lt_of_le_of_lt _ ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨h.finite,k.finite⟩))
  apply measure_mono
  intro p hp
  by_cases hf : f p = 0
  · exact .inr (fun hg => hp (by simp [hf,hg]))
  · exact .inl hf

def before (r : ℝ) (f : Mark → ℝ) (p : Mark) := if p.1 ≤ r then f p else 0
def after (r : ℝ) (f : Mark → ℝ) (p : Mark) := if p.1 ≤ r then 0 else f p
lemma partition (r : ℝ) (f : Mark → ℝ) (p : Mark) : before r f p + after r f p = f p := by
  unfold before after; split <;> simp

lemma before_nn (r : ℝ) (h : ∀ p, 0 ≤ f p) (p) : 0 ≤ before r f p := by
  unfold before; split <;> simp [h]
lemma after_nn (r : ℝ) (h : ∀ p, 0 ≤ f p) (p) : 0 ≤ after r f p := by
  unfold after; split <;> simp [h]

lemma cut (h : Slab a s t f) (r : ℝ) :
    Slab a s r (before r f) ∧ Slab a r t (after r f) := by
  have hm : MeasurableSet {p : Mark | p.1 ≤ r} :=
    measurableSet_le measurable_fst measurable_const
  obtain ⟨C,hC⟩ := h.size
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  constructor
  · refine ⟨Measurable.ite hm h.meas measurable_const,⟨C,fun p => ?_⟩,fun p hp => ?_,
      lt_of_le_of_lt (measure_mono ?_) h.finite⟩
    · unfold before; split <;> simp [hc,hC]
    · unfold before; split
      · rename_i hpr
        exact h.time p fun hh => hp ⟨hh.1,hpr⟩
      · rfl
    · exact fun p hp he => hp (by simp [before,he])
  · refine ⟨Measurable.ite hm measurable_const h.meas,⟨C,fun p => ?_⟩,fun p hp => ?_,
      lt_of_le_of_lt (measure_mono ?_) h.finite⟩
    · unfold after; split <;> simp [hc,hC]
    · unfold after; split
      · rfl
      · rename_i hpr
        exact h.time p fun hh => hp ⟨not_le.mp hpr,hh.2⟩
    · exact fun p hp he => hp (by simp [after,he])

end Slab

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} (N : Noise a P ℱ)

lemma Noise.step_add (hs : 0 ≤ s) (ht : s ≤ t) (h : Slab a s t f) (k : Slab a s t g) :
    N.step (fun p => f p + g p) =ᵐ[P] fun ω => N.step f ω + N.step g ω := by
  filter_upwards [N.finite hs ht h,N.finite hs ht k] with ω hf hg
  simp only [step,compensated,raw,integral_add hf hg,integral_add h.integrable k.integrable]
  ring

open Slab in
lemma Noise.step_split (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) (h : Slab a s t f) :
    (fun ω => N.step (before r f) ω + N.step (after r f) ω) =ᵐ[P] N.step f := by
  obtain ⟨hl,hu⟩ := h.cut r
  filter_upwards [N.finite hs hr hl,N.finite (hs.trans hr) ht hu] with ω hf hg
  simp only [step,compensated,raw]
  rw [sub_add_sub_comm,← integral_add hf hg,← integral_add hl.integrable hu.integrable]
  simp only [partition]

end StableHeat.Poisson
