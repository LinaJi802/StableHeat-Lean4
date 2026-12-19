import StableHeat.Success.Record

/-! Right continuity extends all the rational tests along a post-jump curve. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}

variable {X Y₀ : ℝ → States}
variable {H : Target}

lemma net_cont : Continuous net :=
  (mass_cont.comp continuous_fst).sub (mass_cont.comp continuous_snd)
lemma lens_cont (hr : 0 < r) (x) : Continuous (localTest (lens r x)) := by
  have h := lens_test hr x
  obtain ⟨B,hB⟩ := h.smooth.bb.bound
  have he := eval_continuous h.1.continuous hB
  exact (he.comp continuous_fst).sub (he.comp continuous_snd)

lemma Good.after (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    IsRightContinuous (fun t => state a d μ (s+max t 0) ω) := by
  have hi := (h.cadlag ha hd).isRightContinuous
  intro x
  rcases le_or_gt 0 x with hx|hx
  · have he (r) (hr : 0 ≤ r) : s+max r 0 = max (s+r) 0 := by
      rw [max_eq_left hr,max_eq_left (add_nonneg hs hr)]
    refine ((hi (s+x)).comp (f := fun t => s+t)
      (continuous_const.add continuous_id').continuousWithinAt
        (fun r hr => add_lt_add_right (show x < r from hr) s)).congr ?_ ?_
    · intro r hr
      simp only [Function.comp_apply,he r (hx.trans (le_of_lt hr))]
    · simp only [Function.comp_apply,he x hx]
  refine (continuousWithinAt_const (b := state a d μ (s+0) ω)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with r hr
    rw [max_eq_right (le_of_lt hr)]
  rw [max_eq_right hx.le]

namespace Target
lemma record.congr (h : H.record x T X) (ht : 0 ≤ T) (he : ∀ r, 0 ≤ r → X r = Y₀ r) :
    H.record x T Y₀ := by
  constructor
  · intro q
    rw [← he _ (check_mem ht q).1]
    exact h.1 q
  intro i q
  rw [← he _ (check_mem (H.range i).1 q).1]
  exact h.2 i q

lemma record.last (h : H.record x T X) (ht : 1/2 ≤ T) :
    H.floor ≤ net (X T) ∧ net (X T) ≤ H.K := by
  obtain ⟨q,hq⟩ := exists_rat_gt T
  have hi := h.1 q
  rw [checkTime,min_eq_left (hq.le.trans (le_max_right _ _))] at hi
  exact ⟨(mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num) ht H.hβ.le) H.hz.le).trans
    hi.1,hi.2⟩

lemma record.mass (h : H.record x T X) (hr : regularPair X) (ht : t ∈ Icc 0 T) :
    H.z*t^H.β ≤ net (X t) ∧ net (X t) ≤ H.K := by
  have hn := IsRightContinuous.continuous_comp hr net_cont
  have hi : Continuous fun v : ℝ => H.z * (max v 0)^H.β :=
    continuous_const.mul ((continuous_rpow_const H.hβ.le).comp (continuous_id'.max continuous_const))
  constructor
  · refine sub_nonneg.mp (check_right (f := fun v => net (X v) - H.z*v^H.β) le_rfl ht
      (hn.sub hi.isRightContinuous) (fun q => sub_nonneg.mpr (h.1 q).1))
  exact sub_nonneg.mp (check_right (f := fun v => H.K - net (X v)) le_rfl ht
    (IsRightContinuous.const.sub hn) (fun q => sub_nonneg.mpr (h.1 q).2))

lemma record.inside (h : H.record x T X) (hr : regularPair X)
    (hT : 1/2 ≤ T) (ht : t ∈ Icc 0 (H.span i)) :
    Cut.inside (lens (grid i) x) H.K (X t) := by
  have hn := IsRightContinuous.continuous_comp hr net_cont
  have hl := IsRightContinuous.continuous_comp hr (lens_cont (grid_pos i) x)
  exact ⟨(h.mass hr ⟨ht.1,ht.2.trans ((H.range i).2.trans (by linarith only [hT]))⟩).2,
    sub_nonneg.mp (check_right (f := fun v => 2*localTest (lens (grid i) x) (X v)-net (X v))
      le_rfl ht ((IsRightContinuous.const.mul hl).sub hn) (fun q => sub_nonneg.mpr (h.2 i q)))⟩

end Target
end StableHeat.Cut
