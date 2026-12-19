import StableHeat.Physical.Cutoff

/-! Domination of a two-coordinate remainder by the stable jump cost.
The lower bound on the width may depend on the pre-jump state. -/
noncomputable section
namespace StableHeat
open Real Set Filter Topology MeasureTheory SPDE Jet Jump
namespace Jump.Tune
variable (q : Tune) {b A e j r : ℝ}

lemma rem_cost (x) (hA : 0 ≤ A) (hb : 0 < b) (hw : b ≤ q.σ A) (he : |e| ≤ j) :
    |q.rem x A (x+e) (A+j)| ≤ 5*Jump.cost b j := by
  have hj := (abs_nonneg _).trans he
  have hs := q.slope_pos hA
  have hp := q.slope_le hA
  have ht := mul_le_of_le_one_left hj hp
  have hu := mul_nonneg hs.le hj
  rw [abs_of_nonneg (q.rem_nn _ _ hA (add_nonneg hA hj)),Jump.cost,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 5)]
  refine le_min ((q.tangent_upper x e hA hj).trans ?_) (by
    linarith only [q.rem_linear x e hA hj,he])
  have hd : b ≤ q.B+A := hw.trans ((q.σ_le hA).trans (q.dB.trans (le_add_of_nonneg_right hA)))
  have h₁ : q.slope A*Jump.cost (q.B+A) j ≤ j^2/b :=
    (mul_le_of_le_one_left (Jump.cost_nn (q.den hA).le hj) hp).trans
      ((min_le_left _ _).trans (div_le_div_of_nonneg_left (sq_nonneg j) hb hd))
  have h₂ : slack x (q.σ A) (x+e) (q.σ A+q.slope A*j) ≤ j^2/b := by
    have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at he'
    have hn := hw.trans ((le_abs_self _).trans (abs_N₂ x (q.σ A)))
    rw [le_div_iff₀ hb]
    linarith only [slack_quadratic x (q.σ A) e (q.slope A*j),he',pow_le_pow_left₀ hu ht 2,
      mul_le_mul_of_nonneg_right hn (slack_nn x (q.σ A) (x+e) (q.σ A+q.slope A*j))]
  linarith only [h₁,h₂,div_nonneg (sq_nonneg j) hb.le]

end Jump.Tune
namespace Physical
variable (q : Tune) {b j r d ε : ℝ} {F G : Test Bool} {v x : Vec Bool}

lemma cost_norm (hb : 0 < b) (hj : 0 ≤ j) (hr : 0 ≤ r) (hu : j ≤ 2*r) :
    Jump.cost b j ≤ (2+4/b)*Jet.cost r := by
  have hp := div_nonneg (by norm_num : (0:ℝ) ≤ 4) hb.le
  rw [Jet.cost,Jet.cap,Jump.cost]
  rcases le_total 1 r with h|h
  · rw [min_eq_left h,one_mul]
    exact (min_le_right _ _).trans (hu.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hp) hr))
  · rw [min_eq_right h]
    refine (min_le_left _ _).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hj hu 2)
      hb.le).trans ?_)
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num,div_eq_mul_inv,div_eq_mul_inv,← sq]
    nlinarith only [sq_nonneg r]

lemma composed_rem (F G : Test Bool) (ε x v) :
    (diffTest q F G ε).rem x v =
      q.rem (F.val x-G.val x) (F.val x+G.val x+ε)
        (F.val x-G.val x+(F.diff x v-G.diff x v)) (F.val x+G.val x+ε+(F.diff x v+G.diff x v)) +
      q.grad (F.val x-G.val x) (F.val x+G.val x+ε) (F.rem x v-G.rem x v) (F.rem x v+G.rem x v) := by
  simp only [Test.rem,Test.diff,diff_val,Tune.rem,diff_dir,Tune.grad,add_sub_cancel_left]
  rw [show F.val x-G.val x+(F.val (x+v)-F.val x-(G.val (x+v)-G.val x)) =
    F.val (x+v)-G.val (x+v) by ring,show F.val x+G.val x+ε+
    (F.val (x+v)-F.val x+(G.val (x+v)-G.val x)) = F.val (x+v)+G.val (x+v)+ε by ring]
  ring

def remConst (ε : ℝ) := 5*(2+4/q.σ ε)+4

lemma bounded_rem (hd : d ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    |(bounded q d ε).rem x v| ≤ remConst q ε*Jet.cost ‖v‖ := by
  let F := cutoff d false
  let G := cutoff d true
  have hw : ε ≤ F.val x+G.val x+ε := le_add_of_nonneg_left
    (add_nonneg (cut_bounds hd.1 hx _).1 (cut_bounds hd.1 hx _).1)
  have hF := cut_step hd.1 hx hv false
  have hG := cut_step hd.1 hx hv true
  have ht := q.rem_cost (F.val x-G.val x) (he.le.trans hw) (q.σ_pos he)
    (q.σ_mono he.le hw) (sub_sum hF.1 hG.1)
  have hc := cost_norm (q.σ_pos he) (add_nonneg hF.1 hG.1) (norm_nonneg v)
    (by rw [two_mul]; exact add_le_add hF.2 hG.2)
  have hg := q.grad_le (F.val x-G.val x) (F.rem x v-G.rem x v)
    (F.rem x v+G.rem x v) (he.le.trans hw)
  have hs : |F.rem x v|+|G.rem x v| ≤ Jet.cost ‖v‖+Jet.cost ‖v‖ :=
    add_le_add (cut_rem hd hx hv _) (cut_rem hd hx hv _)
  rw [bounded,composed_rem,remConst]
  refine (abs_add_le _ _).trans ?_
  unfold F G at *
  linarith only [ht,hc,hg,(abs_sub _ _).trans hs,(abs_add_le _ _).trans hs]

end Physical
end StableHeat
