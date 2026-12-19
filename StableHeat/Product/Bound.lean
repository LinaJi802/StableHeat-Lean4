import StableHeat.Product.Grid

/-! Iteration with an exponential factor and vanishing cross variation. -/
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


lemma compound (hs : 0 ≤ s) (ht : s ≤ t) (hL : 0 ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x ≤ exp (4*L*s)*c) :
    (1+4*L*(t-s))*x + y ≤ exp (4*L*t)*(c+y) := by
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left hy (Real.one_le_exp (by
    have := hs.trans ht; positivity)))
  have h := Real.add_one_le_exp (4*L*(t-s))
  rw [add_comm] at h
  refine (mul_le_mul_of_nonneg_right h hx).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← exp_add]
  ring_nf

def toll (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K T : ℝ) (n l : ℕ) :=
  ∫ ω, errorAt a d u v f g K (tick T n l) (tick T n (l+1)) ω ∂base a

lemma bond_grid (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K)
    (ht : 0 ≤ T) (n l) :
    (∫ ω in clear a d u v f g K T n l, bond a d u v f g K (tick T n l) ω ∂base a) ≤
      exp (4*L*tick T n l)*(net u*net v + ∑ i ∈ Finset.range l, toll a d u v f g K T n i) := by
  induction l with
  | zero =>
    simp only [tick_zero,Finset.range_zero,Finset.sum_empty,add_zero,mul_zero,exp_zero,one_mul]
    exact bond_zero ha hd hu hv hf hg hk _
  | succ l ih =>
    have hs := (tick_zero T n).symm.trans_le (tick_mono ht n (Nat.zero_le l))
    have hl := tick_mono ht n (Nat.le_succ l)
    rw [Finset.sum_range_succ,← add_assoc]
    refine (bond_step (E := clear a d u v f g K T n (l+1)) ha hd hu hv hf hg hk hs hl
      (clear_past a d u v hf.reg.bb hg.reg.bb K ht n l) (fun ω h => h _ le_rfl)
      (fun _ h i hi => h _ (Nat.le_succ_of_le hi))).trans ?_
    exact compound hs hl hf.pos (integral_nonneg (fun _ => bond_nn _ _ _ _ _ _ _ _ hk))
      (integral_nonneg (fun _ => error_nn ..)) ih

theorem short_product (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0) (hk : 0 ≤ K)
    (ht : 0 ≤ T) :
    (∫ ω in safePair a d u v f g K T, bond a d u v f g K T ω ∂base a) ≤
      exp (4*L*T)*(net u*net v) := by
  have hi := ((bracket_limit ha hd u v hf hg h ht hk).const_add (net u*net v)).const_mul
    (exp (4*L*T))
  rw [add_zero] at hi
  refine ge_of_tendsto hi (Eventually.of_forall fun n => ?_)
  have he := bond_grid ha hd hu hv hf hg hk ht n (n+1)
  rw [tick_end] at he
  have hsum : (∫ ω, bracket a d u v f g T K n ω ∂base a) =
      ∑ i ∈ Finset.range (n+1), toll a d u v f g K T n i :=
    integral_finsetSum (Finset.range (n+1)) (fun i _ => error_int a d u v hf.reg.bb hg.reg.bb hk
      (tick T n i) (tick T n (i+1)))
  rw [hsum]
  refine (setIntegral_mono_set (bond_int a d u v hf.reg.bb hg.reg.bb hk T).integrableOn
    (ae_of_all _ fun _ => bond_nn _ _ _ _ _ _ _ _ hk) ?_).trans he
  exact Eventually.of_forall fun _ hw => mem_iInter.mp hw n

end StableHeat.Cut
