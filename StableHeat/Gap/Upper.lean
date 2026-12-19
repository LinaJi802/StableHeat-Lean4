import StableHeat.Gap.FirstOdd

/-! The odd mode precludes any faster Gaussian convergence. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


open Heat Mix

lemma odd_test (Q : Frame a) (h : Decay Q d) : d ≤ p a - Lambda a := by
  obtain ⟨C,hC,h⟩ := h
  let P := canonical a Q.ha
  have he : Function.Even P.F := canonical_even Q.ha
  obtain ⟨B,hB,hb⟩ := fast_D P he (1/3) (by norm_num)
  let u (r x) := amp (p a) r * P.D (x/√r)
  have hu (t : ℝ) (ht : 1 ≤ t) : Killed 1 t (Mix.potential a) u := by
    have hW : StableHeat.W a = P.W := W_eq Q.ha
    unfold Mix.potential
    rw [hW]
    simpa only [one_mul,u,amp,Killed] using!
      segment ((odd_stationary P he).pure 1) zero_lt_one ht
  have h₀ (x) : |u 1 x| ≤ B * wide (Lambda a) 1 x := by
    simpa [u,wide,bell,amp] using hb x
  obtain ⟨x,_,hx⟩ := oddG_nontrivial P
  rw [P.oddG_eq] at hx
  have hp := pos_of_mul_pos_right hx (exp_pos _).le
  by_contra! hd
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hd)).const_mul_atTop hp
  obtain ⟨t,ht,hlt⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hlim.eventually (eventually_gt_atTop (C*B)))).exists
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨c,hc⟩ := h zero_lt_one ht (hu t ht) B hB h₀
  have hl (y) : |u t y - c*Q.H t y| ≤ C*(1/t)^d*B*amp (Lambda a) t :=
    (hc y).trans (mul_le_mul_of_nonneg_left (bell_le _ (by norm_num) ht' _) (by positivity))
  have h₁ := (abs_le'.mp (hl (x*√t))).2
  have h₂ := (abs_le'.mp (hl (-(x*√t)))).1
  have hn := (sqrt_pos_of_pos ht').ne'
  simp only [u,Frame.H,Ground.H,neg_div,mul_div_cancel_right₀ _ hn,weight,neg_sq,
    Q.G.ψ_even x] at h₁ h₂
  rw [P.D_odd he x] at h₂
  have H : amp (p a) t * (-P.D x) ≤ C*(1/t)^d*B*amp (Lambda a) t := by linarith only [h₁,h₂]
  have hi := mul_lt_mul_of_pos_right hlt (mul_pos (rpow_pos_of_pos ht' (-d))
    (amp_pos (Lambda a) ht'))
  change C*B*(t^(-d)*amp (Lambda a) t) < -P.D x*t^(d-(p a-Lambda a))*
    (t^(-d)*amp (Lambda a) t) at hi
  rw [mul_assoc (-P.D x),← mul_assoc (t^(_ : ℝ)),← rpow_add ht',amp,← rpow_add ht' (d-(p a-Lambda a) + -d),
    show d-(p a-Lambda a)+ -d + -(Lambda a+1/2) = -(p a+1/2) by ring] at hi
  rw [one_div,inv_rpow ht'.le,← rpow_neg ht'.le,amp,amp] at H
  linarith only [H,hi]

theorem gap_upper (ha : a ∈ Ioo (1:ℝ) 2) : gap a ≤ delta a := by
  rw [delta_eq ha]
  apply csSup_le
  · obtain ⟨Q⟩ := frame ha
    obtain ⟨d,hd,h⟩ := Q.some_decay
    exact ⟨0,⟨le_rfl,zero_le_one⟩,Q,(h.slow hd.le).gaussian⟩
  rintro d ⟨hd,Q,hQ⟩
  exact odd_test Q (hQ.uniform hd.1)

end StableHeat.Gap

