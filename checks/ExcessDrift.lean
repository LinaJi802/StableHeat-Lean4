import checks.ExcessFormula

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



namespace Couple
variable (H : Couple a d μ ν m)
include H

lemma interval (h : Good a d μ ω) (v : Good a d ν ω)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    excess a d μ ν t ω = fade a d (t-s) * excess a d μ ν s ω +
      ∑ p ∈ h.points t, if s < p.1 then gapSize a d μ ν ω p * fade a d (t-p.1) else 0 := by
  have hf (q : ℝ) : fade a d (t-s) * fade a d (s-q) = fade a d (t-q) := by
    rw [fade,fade,fade,← exp_add]; ring_nf
  have h₀ := hf 0
  simp only [sub_zero] at h₀
  rw [H.series h v (hs.trans hst) le_rfl,H.series h v hs hst,mul_add,← mul_assoc,h₀,
      add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ite_eq_left (h.supported hp).2]
  rcases le_or_gt p.1 s with he|he
  · rw [ite_eq_left he,ite_eq_right he.not_gt,add_zero,mul_left_comm,hf]
  simp [he,he.not_ge]

lemma no_activity (h : Good a d μ ω) (v : Good a d ν ω)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : ∀ p ∈ h.points t, p.1 ≤ s) :
    excess a d μ ν t ω = fade a d (t-s) * excess a d μ ν s ω := by
  rw [H.interval h v hs hst,Finset.sum_eq_zero fun p hp => ite_eq_right (ht p hp).not_gt,add_zero]

lemma exponential_lower (h : Good a d μ ω) (v : Good a d ν ω) (ht : 0 ≤ t) :
    0 < fade a d t * m ∧ fade a d t * m ≤ excess a d μ ν t ω := by
  rw [H.series h v ht le_rfl]
  refine ⟨mul_pos (fade_pos ..) H.pos,le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => ?_)⟩
  split
  · exact mul_nonneg (sub_nonneg.mpr
      (h.ordered_size (zero_lt_one.trans H.ha.1) H.hd.le H.order p)) (fade_pos ..).le
  exact le_rfl

lemma path_positive : ∀ᵐ ω ∂base a, ∀ t : ℝ, 0 ≤ t → 0 < excess a d μ ν t ω := by
  filter_upwards [good H.ha H.hd μ, good H.ha H.hd ν] with ω h v t ht
  exact lt_of_lt_of_le (H.exponential_lower h v ht).1 (H.exponential_lower h v ht).2

end Couple

end StableHeat.Cut

#print axioms StableHeat.Cut.Couple.interval
#print axioms StableHeat.Cut.Couple.no_activity
#print axioms StableHeat.Cut.Couple.exponential_lower
#print axioms StableHeat.Cut.Couple.path_positive

