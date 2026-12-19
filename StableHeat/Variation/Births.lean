import StableHeat.Variation.Disjoint

/-! Pathwise variation controls from the total size of the effective jumps, including their integrability. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}


namespace Good
variable (hw : Good a d μ ω)
def deposit (t : ℝ) := ∑ p ∈ hw.points t, size a d μ ω p
lemma deposit_nn (t) : 0 ≤ hw.deposit t := Finset.sum_nonneg fun _ _ => size_nn ..

lemma subset {s t : ℝ} (hst : s ≤ t) : hw.points s ⊆ hw.points t := by
  intro p hp
  obtain ⟨hl,he⟩ := hw.mem.mp hp
  exact hw.mem.mpr ⟨live_mono _ _ _ _ hst hl,he⟩

lemma deposits : Monotone hw.deposit :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (hw.subset h) fun _ _ _ => size_nn ..

lemma receipt (hst : s ≤ t) :
    (∑ p ∈ hw.points t, reward a d μ s t (fun _ _ => 1) ω p) = hw.deposit t - hw.deposit s := by
  have he : hw.deposit s =
      ∑ p ∈ hw.points t, if p.1 ≤ s then size a d μ ω p else 0 := by
    refine Eq.trans ?_ (Finset.sum_subset (hw.subset hst) ?_)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [ite_eq_left (hw.supported hp).2]
    intro p hp hn
    exact ite_eq_right fun hs => hn (hw.mem.mpr
      ⟨⟨⟨(hw.supported hp).1,hs⟩,(hw.mem.mp hp).1.2⟩,(hw.mem.mp hp).2⟩)
  rw [he,deposit,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases le_or_gt p.1 s with h|h
  · rw [reward,ite_eq_right (fun h' => h'.1.not_ge h),ite_eq_left h,sub_self]
  rw [reward,ite_eq_left (show p.1 ∈ Ioc s t from ⟨h,(hw.supported hp).2⟩),mul_one,
    ite_eq_right (not_le.mpr h),sub_zero]

lemma mass_bound (ha : 0 < a) (hd : 0 ≤ d) (hk : 0 ≤ kill a d) (ht : 0 ≤ t) (hT : t ≤ T) :
    mass (state a d μ t ω) ≤ mass μ + hw.deposit T := by
  have h := hw.line ha hd (Moving.backward (BB.const 1) t) le_rfl ht
  have hj : (fun r => P (t-r) (fun _ => 1)) = (fun _ _ => 1) := by ext; simp
  rw [hj] at h
  have hh := h.inc
  have hn : (∫ r in Ioc (0:ℝ) t, slope a d (fun _ _ => 1) (fun _ _ => 0)
      (fun r => state a d μ r ω) r) ≤ 0 := by
    refine integral_nonpos fun r => ?_
    rw [slope,eval_const,mul_comm (0:ℝ),mul_zero,eval_one]
    exact sub_nonpos.mpr (mul_nonneg hk (mass_nn _))
  rw [eval_one,eval_one,state_zero,hw.receipt ht] at hh
  linarith only [hh,hn,hw.deposit_nn 0,hw.deposits hT]

lemma deposit_income (hi : Integrable (income a d μ T 1 ω) (N ω)) :
    hw.deposit T = sumN (income a d μ T 1) ω := by
  rw [sumN,income,hw.reward_sum le_rfl _ hi]
  exact Finset.sum_congr rfl fun p hp => by rw [reward,ite_eq_left (hw.supported hp),mul_one]

def moments (f : ℝ → ℝ) (T : ℝ) : Finset ℝ :=
  ((hw.points T).filter fun p => f p.2.1 ≠ 0).image Prod.fst

lemma instant (hr : r ∈ hw.moments f T) :
    ∃ p : Mark, N ω {p} = 1 ∧ N ω (level p.1) = 1 ∧ f p.2.1 ≠ 0 ∧ p.1 = r := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hr
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
  exact ⟨p,(hw.mem.mp hp).2,(hw.atPoint (hw.has_atom hp)).2.1.2,hf,he⟩

lemma no_birth (hT : t ≤ T) (hn : ∀ r ∈ hw.moments f T, r ∉ Ioc s t) :
    (∑ p ∈ hw.points t, reward a d μ s t (fun _ => f) ω p) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  unfold reward
  split
  · rename_i h
    have he : f p.2.1 = 0 := by
      by_contra h'
      exact hn p.1 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw.subset hT hp,h'⟩)) h
    simp only [he,mul_zero]
  rfl

end Good
end StableHeat.Cut

