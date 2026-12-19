import checks.HaltGridIncrement

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def reduction (L t : ℝ) := exp (-(4*L*t))

lemma reduction_pos (L t) : 0 < reduction L t := exp_pos _

lemma reduction_le (hL : 0 ≤ L) (ht : 0 ≤ t) : reduction L t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma reduce_step (hs : 0 ≤ s) (ht : s ≤ t) (hL : 0 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    reduction L t * ((1+4*L*(t-s))*x + y) ≤ reduction L s * x + y := by
  rw [mul_add,← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hx)
    (mul_le_of_le_one_left hy (reduction_le hL (hs.trans ht)))
  have hh := Real.add_one_le_exp (4*L*(t-s))
  rw [add_comm] at hh
  refine (mul_le_mul_of_nonneg_left hh (reduction_pos L t).le).trans_eq ?_
  rw [reduction,reduction,← exp_add]
  congr 1
  ring

def discounted (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (L K t : ℝ) (w : World) :=
  reduction L t * bond a d u v f g K t w

lemma discounted_int (a d u v) (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K) (t) :
    Integrable (discounted a d u v f g L K t) (base a) :=
  (bond_int a d u v hf.reg.bb hg.reg.bb hk t).const_mul _

lemma discounted_nn (a d u v f g L) (hk : 0 ≤ K) (t w) :
    0 ≤ discounted a d u v f g L K t w :=
  mul_nonneg (reduction_pos _ _).le (bond_nn _ _ _ _ _ _ _ _ hk)

lemma discounted_bound (a d u v f g) (hL : 0 ≤ L) (hk : 0 ≤ K) (w t) (ht : 0 ≤ t) :
    ‖discounted a d u v f g L K t w‖ ≤ K*K := by
  rw [Real.norm_eq_abs,abs_of_nonneg (discounted_nn _ _ _ _ _ _ _ hk t w)]
  refine (mul_le_of_le_one_left (bond_nn a d u v f g t w hk) (reduction_le hL ht)).trans ?_
  exact mul_le_mul (cap_le ..) (cap_le ..) (cap_nn hk _) hk

lemma moving_test (hf : Mask f L) (hr : regularPair (walk a d u w)) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun r => track a d u f w r) (Ici t) t := by
  refine (continuousWithinAt_Ioi_iff_Ici.mp
    (IsRightContinuous.continuous_comp hr (test_cont hf) t)).congr ?_ ?_
  · intro r h
    simp only [Function.comp_apply,max_eq_left (ht.trans h)]
    rfl
  simp only [Function.comp_apply,max_eq_left ht]
  rfl

lemma moving_clip (hf : Mask f L) (hr : regularPair (walk a d u w)) (ht : 0 ≤ t) (K) :
    ContinuousWithinAt (fun r => clip a d u f K r w) (Ici t) t :=
  continuousWithinAt_const.min (continuousWithinAt_const.max (moving_test hf hr ht))

lemma discounted_right (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v)
    (hf : Mask f L) (hg : Mask g L) (K) :
    ∀ᵐ w ∂base a, ∀ r, 0 ≤ r → ContinuousWithinAt
      (fun q => discounted a d u v f g L K q w) (Ici r) r := by
  filter_upwards [walk_regular ha hd u,walk_regular ha hd v] with w hu hv r hr
  have hc : Continuous (reduction L) := by unfold reduction; fun_prop
  exact hc.continuousWithinAt.mul ((moving_clip hf hu hr K).mul (moving_clip hg hv hr K))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.reduce_step
#print axioms StableHeat.Cut.Concentration.discounted_bound
#print axioms StableHeat.Cut.Concentration.discounted_right

