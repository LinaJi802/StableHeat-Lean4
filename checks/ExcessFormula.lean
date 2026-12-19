import checks.CommonActivity

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



lemma Good.mass_series (h : Good a d μ ω) (v : Good a d ν ω)
    (ha : 0 < a) (hd : 0 ≤ d) (ho : (ν : Measure ℝ) ≤ μ) (hs : 0 ≤ s) (hst : s ≤ t) :
    mass (state a d ν s ω) = fade a d s * mass ν +
      ∑ p ∈ h.points t, if p.1 ≤ s then size a d ν ω p * fade a d (s-p.1) else 0 := by
  rw [← eval_one,v.expansion ha hd hst,eval_plus _ _ (BB.const 1),
    beam_eval zero_le_one _ _ ν hs (BB.const 1),sum_test _ _ (BB.const 1)]
  simp only [one_mul,show P s (fun _ => 1) = fun _ => 1 from funext (P_const 1 _),
    eval_one,show ∀ q, mass (source a d ν ω q s) = _ from fun q =>
      (eval_one _).symm.trans (shot_mass a d ν ω q s)]
  congr 1
  refine Finset.sum_subset (h.common_activity v ha hd ho t) ?_
  intro p hp hn
  have he := le_of_not_gt (mt (v.points_iff ha hd (h.supported hp).2 (h.has_atom hp)).mpr hn)
  simp [he.antisymm (size_nn ..)]

def gapSize (a d : ℝ) (μ ν : State) (ω : World) (p : Mark) :=
  size a d μ ω p - size a d ν ω p

lemma Couple.series (H : Couple a d μ ν m) (h : Good a d μ ω) (v : Good a d ν ω)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    excess a d μ ν s ω = fade a d s * m +
      ∑ p ∈ h.points t, if p.1 ≤ s then gapSize a d μ ν ω p * fade a d (s-p.1) else 0 := by
  have ha := zero_lt_one.trans H.ha.1
  rw [excess,capital,h.mass_series h ha H.hd.le le_rfl hs hst,
    h.mass_series v ha H.hd.le H.order hs hst,add_sub_add_comm,← mul_sub,H.init,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [gapSize,sub_mul]; split <;> simp

end StableHeat.Cut

#print axioms StableHeat.Cut.Good.mass_series
#print axioms StableHeat.Cut.Couple.series

