import StableHeat.Variation.Clock

/-! Vanishing absolute cross variation for bounded versions of two paths whose jump sets are disjoint. -/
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


def shake (K : ℝ) (Y : ℝ → ℝ) (s t : ℝ) := |cap K (Y t) - cap K (Y s)|
def crossSum (T K : ℝ) (Y Z : ℝ → ℝ) (n : ℕ) :=
  ∑ l ∈ Finset.range (n+1), shake K Y (tick T n l) (tick T n (l+1)) *
    shake K Z (tick T n l) (tick T n (l+1))
lemma shake_nn (K Y s t) : 0 ≤ shake K Y s t := abs_nonneg _
lemma cross_nn (T K Y Z n) : 0 ≤ crossSum T K Y Z n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (shake_nn ..) (shake_nn ..)
lemma Paced.shakes (hy : Paced T R Y W₁) (ht : 0 ≤ T) (K n) :
    ∑ l ∈ Finset.range (n+1), shake K Y (tick T n l) (tick T n (l+1)) ≤ R := by
  obtain ⟨_,_,_,ha,hi⟩ := hy.cap K
  exact partition_bound ht ha (fun s t hs h hT => (hi s t hs h hT).1) n

lemma Paced.bound (hy : Paced T R Y W₁) (ht : 0 ≤ T) (hK : 0 ≤ K) (Z n) :
    crossSum T K Y Z n ≤ R*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hy.shakes ht K n) hK)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (cap_bound hK ..) (shake_nn ..)

lemma separate_mesh (T) (h : Disjoint W₁ W₂) :
    ∀ᶠ n in atTop, ∀ l,
      (∀ s ∈ W₁, s ∉ Ioc (tick T n l) (tick T n (l+1))) ∨
      (∀ t ∈ W₂, t ∉ Ioc (tick T n l) (tick T n (l+1))) := by
  have hu : ∀ᶠ n in atTop, ∀ s ∈ W₁, ∀ t ∈ W₂, stride T n < |s-t| := by
    refine (eventually_all_finite W₁.finite_toSet).mpr fun s hs =>
      (eventually_all_finite W₂.finite_toSet).mpr fun t ht => ?_
    have hn : s ≠ t := fun he => Finset.disjoint_left.mp h hs (he.symm ▸ ht)
    exact (stride_lim T).eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))
  filter_upwards [hu] with n hn l
  by_contra! he
  obtain ⟨⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩ := he
  have h₁ := tick_succ T n l
  exact (hn s hs t ht).not_ge (abs_le.mpr
    ⟨by linarith [hs'.1,ht'.2],by linarith [ht'.1,hs'.2]⟩)

lemma Paced.cross (hy : Paced T R Y W₁) (hz : Paced T D Z W₂)
    (ht : 0 ≤ T) (h : Disjoint W₁ W₂) (K) :
    Tendsto (crossSum T K Y Z) atTop (𝓝 0) := by
  obtain ⟨C,hC,_,_,hi⟩ := hy.cap K
  obtain ⟨L,hL,_,_,hj⟩ := hz.cap K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => 0) (h := fun n => C*stride T n*D + L*stride T n*R)
    tendsto_const_nhds ?_ (.of_forall fun _ => cross_nn ..) ?_
  · simpa using (((stride_lim T).const_mul C).mul_const D).add
      (((stride_lim T).const_mul L).mul_const R)
  filter_upwards [separate_mesh T h] with n hn
  have hm := stride_nn ht n
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hz.shakes ht K n)
    (mul_nonneg hC hm)) (mul_le_mul_of_nonneg_left (hy.shakes ht K n) (mul_nonneg hL hm)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have he := Finset.mem_range.mp hl
  have hs := (tick_mem ht he.le).1
  have ht' := (tick_mem ht he).2
  have hle := tick_mono ht n (Nat.le_succ l)
  have he' : tick T n (l+1) - tick T n l = stride T n := by rw [tick_succ,add_sub_cancel_left]
  rcases hn l with h|h
  · have hu := (hi _ _ hs hle ht').2 h
    rw [he'] at hu
    exact (mul_le_mul_of_nonneg_right hu (shake_nn ..)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hL hm) (shake_nn ..)))
  have hu := (hj _ _ hs hle ht').2 h
  rw [he'] at hu
  rw [mul_comm (shake K Y _ _)]
  exact (mul_le_mul_of_nonneg_right hu (shake_nn ..)).trans
    (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC hm) (shake_nn ..)))

end StableHeat.Cut

