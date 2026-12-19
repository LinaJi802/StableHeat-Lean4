import checks.StrictByVariation

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open Manuscript.Details
variable {T : ℝ} {w U : ℝ → ℝ}

/-- In the equal-data case the cooperative linear system for differences
has zero initial condition. For strict data use variation of constants. -/
lemma same_start (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hW : 0 < W 0) (hw : W 0 = w 0) (hx : x ∈ Icc 0 T) : U x ≤ u x := by
  have hu : ContinuousOn u (Icc 0 T) := fun t ht => (h.du t ht).continuousWithinAt
  have hv : ContinuousOn U (Icc 0 T) := fun t ht => (k.du t ht).continuousWithinAt
  have hz : ContinuousOn W (Icc 0 T) := fun t ht => (k.dw t ht).continuousWithinAt
  have he := cooperative (hx.1.trans hx.2) (f := fun t => w t-W t) (g := fun t => u t-U t)
    (A := fun t => (a-1)*(u t-t)) (B := fun t => (a-1)*W t)
    (C := fun _ => 2) (D := fun t => t-u t-U t)
    (fun t ht => ((h.dw t ht).sub (k.dw t ht)).congr_deriv (by ring))
    (fun t ht => (trial_differences h k (hW.trans_eq hw) hW ht).2)
    (sub_nonneg.mpr hw.le) (by simp [h.zero,k.zero])
    (fun t ht => mul_nonneg (sub_pos.mpr ha).le (pair_pos k hW ht).le)
    (fun _ _ => by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact sub_nonneg.mp (he x hx).2.1

lemma read_slope (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hw : 0 < w 0) (hW : 0 < W 0) (ht : 0 < T) (hu : U T < u T) :
    ∀ x ∈ Icc 0 T, a*W x < a*w x := by
  have h₀ : W 0 < w 0 := by
    by_contra! he
    rcases he.eq_or_lt with e|e
    · exact hu.not_ge (same_start ha k h hw e ⟨ht.le,le_rfl⟩)
    exact hu.not_ge (strict_order ha k h hw e ⟨ht,le_rfl⟩).2.le
  exact fun _ hx => mul_lt_mul_of_pos_left (strictly_larger ha h k hW h₀ hx)
    (zero_lt_one.trans ha)

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.same_start
#print axioms Manuscript.Enclosure.read_slope
