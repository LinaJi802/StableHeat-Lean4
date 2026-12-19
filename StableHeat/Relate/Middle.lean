import StableHeat.Relate.Window
import StableHeat.Localize.Costs

/-! The middle interval is close to a one-dimensional evolution. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


variable {R : ℝ}

lemma Local.none (a : ℝ) (hR : 1 ≤ R) (hh : 0 < h) : Local a R 1 h zero :=
  ⟨hR,zero_le_one,hh,data_zero,fun _ => by unfold zero; positivity⟩

namespace Model
variable (M : Model a)

lemma incomplete (H : Hit a ε δ) (hh : ε ≤ h) (I : Window h l)
    (J : Local a R 1 h g) :
    Cost I.s I.t (potential a) (hazard a ε δ g) (M.lateFee R * I.err a) := by
  have h₀ : Cost I.s I.t (potential a) (hazard a ε δ zero) 0 :=
    Cost.of_le (fun r hr => H.ceil (I.spos.trans_le hr.1))
  have h₁ := M.after H data_zero J hh I.spos I.st
  simp only [zero,zero_add,one_rpow,mul_one,I.left] at h₁
  apply (h₀.chain h₁).mono
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (I.err_theta M.ha) (M.lateFee_pos J.hR).le

lemma middle (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {ε δ h l g}, Hit a ε δ → ε ≤ h → ∀ I : Window h l,
      Local a R 1 h g → near M.toFrame I.t (flow a ε δ g I.t) (C*I.err a) := by
  obtain ⟨C,hC,h⟩ := M.gap_est
  have hF := M.fee_pos
  have hL := M.lateFee_pos hR
  have hB := M.edge_pos
  refine ⟨(M.fee+M.lateFee R+C)*M.edge,by positivity,?_⟩
  intro ε δ h₁ h₂ g H hh I J
  let F := flow a ε δ g
  have hs := I.spos
  have ht := I.tpos
  have hst := I.st
  have he := H.killed J.hg hs hst
  have hf : Data (F I.s) := ⟨he.seg.bb _ (left_mem_Icc.mpr hst), H.nn J.hg hs⟩
  obtain ⟨v,hv,hv₀,hn⟩ := M.toFrame.solve hf hs I.t
  have h₀ (x) : |v I.s x| ≤ M.edge*wide (Lambda a) I.s x := by
    rw [hv₀,abs_of_nonneg (hf.nn x)]
    exact M.wide_upper H J.hg (hh.trans I.hs) x
  obtain ⟨c,hc⟩ := h hs hst hv _ hB h₀
  have hev : ∀ y, v I.s y ≤ M.top * M.H I.s y := by
    rw [hv₀]; exact M.upper H J.hg (hh.trans I.hs)
  have hu (x) : v I.t x ≤ M.edge * wide (Lambda a) I.t x := by
    rw [edge,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (M.H_wide ht x) M.top_pos.le)
    exact hv.lower.below ((M.eig hs hst).scale hs M.top).seg hst (M.rate hs _) hev
      (fun _ _ _ => le_rfl) x
  have hp := I.err_pos a
  have h₁₀ := M.incomplete H hh I J
  have h₀₁ : Cost I.s I.t (hazard a ε δ g) (potential a) (M.fee*I.err a) :=
    (M.cost H.small.1 hs hst (fun r hr => H.floor J.hg (hs.trans_le hr.1))).mono
      (mul_le_mul_of_nonneg_left (I.err_small M.ha H.small.1 hh) hF.le)
  refine ⟨c,fun x => ?_⟩
  have hnn := H.nn J.hg ht x
  have hvn := hn _ (right_mem_Icc.mpr hst) x
  have h₁ := loss' (mul_pos hF hp).le hnn hvn
    (he.compare hv hs hst (H.rate J.hg hs _) hn (by rw [hv₀]; exact fun _ => le_rfl) h₀₁ x)
  have h₂ := loss' (mul_pos hL hp).le hvn hnn
    (hv.compare he hs hst (M.rate hs _) (fun r hr => H.nn J.hg (hs.trans_le hr.1))
      (by rw [hv₀]; exact fun _ => le_rfl) h₁₀ x)
  have hx := hc x
  rw [I.mid] at hx
  change |v I.t x - c*M.H I.t x| ≤ C*I.err a*M.edge*wide (Lambda a) I.t x at hx
  let m := M.edge*wide (Lambda a) I.t x
  have hm : 0 ≤ m := mul_nonneg hB.le (bell_pos _ _ ht _).le
  have hy := M.wide_upper H J.hg ((hh.trans I.hs).trans hst) x
  have h₁' := mul_le_mul_of_nonneg_left hy (mul_pos hF hp).le
  have h₂' := mul_le_mul_of_nonneg_left (hu x) (mul_pos hL hp).le
  have hy₁ := mul_nonneg (mul_pos hF hp).le hm
  have hy₂ := mul_nonneg (mul_pos hL hp).le hm
  unfold m at hy₁ hy₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₁',h₂',hy₁,hy₂,(abs_le.mp hx).1,(abs_le.mp hx).2]

end Model

lemma anchored {Q : Frame a} (ht : 0 < t) (h : near Q t f D) (hD : 0 ≤ D) (x) :
    |f x - (f 0/Q.H t 0)*Q.H t x| ≤
      (1+Q.A/Q.G.H 0)*D*wide (Lambda a) t x := by
  obtain ⟨c,hc⟩ := h
  have h₀ := hc 0
  have hp := Q.pos ht 0
  have hg := Q.G.H_pos 0
  have he : |c-f 0/Q.H t 0| ≤ D/Q.G.H 0 := by
    rw [← mul_div_cancel_right₀ c hp.ne',← sub_div,abs_div,abs_of_pos hp,abs_sub_comm,
      div_le_div_iff₀ hp hg]
    have he' : Q.H t 0 = amp (Lambda a) t*Q.G.H 0 := by simp [Frame.H]
    rw [show D*Q.H t 0 = D*amp (Lambda a) t*Q.G.H 0 by rw [he',mul_assoc]]
    exact mul_le_mul_of_nonneg_right
      (h₀.trans (mul_le_mul_of_nonneg_left (bell_le _ (by norm_num) ht _) hD)) hg.le
  have he' := mul_le_mul he (Q.H_wide ht x) (Q.pos ht x).le (div_nonneg hD hg.le)
  rw [show f x - f 0/Q.H t 0*Q.H t x = (f x-c*Q.H t x)+(c-f 0/Q.H t 0)*Q.H t x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (Q.pos ht x)]
  apply (add_le_add (hc _) he').trans
  exact le_of_eq (by ring)

end StableHeat.Mix
