import StableHeat.Transform.Score

/-! Two-sided differentiation at a positive mass. Compare both secants at
the same time to avoid differentiating the nonlinear heat kernel at time zero.
The singularity in their log ratio is bounded by an integrable heat envelope. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

/-- The right secant limit at positive times. -/
def B (a L : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  sSup {v | ∃ d > 0, diff a L d f t x = v}

def discrepancy (a h : ℝ) := a * (h * Form.Z)^(a-1)

namespace Input
variable (H : Input a L f)
include H

lemma order_strength (hl : L ≤ l) (ht : 0 < t) (x) :
    Y a L f t x ≤ Y a l f t x := by
  simpa only [add_sub_cancel] using H.up (sub_nonneg.mpr hl) ht x

lemma compare_secant (H' : Input a l g) (hd : 0 < δ) (hd' : 0 < d) (ht : 0 < t)
    (h : ∀ s ∈ Ioc 0 t, Cost s t (θrate a L δ f) (θrate a l d g) D) (x) :
    diff a L δ f t x ≤ exp D * diff a l d g t x := by
  obtain ⟨c,hc,hb⟩ := H'.cap hd'.le
  have he : Tendsto (fun s => exp D * (E c s * diff a l d g t x))
      (𝓝[>] (0:ℝ)) (𝓝 (exp D * diff a l d g t x)) := by
    simpa only [E_zero,one_mul] using!
      ((E_cont c).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul_const
        (diff a l d g t x) |>.const_mul (exp D)
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
  have hp : 0 < s := hs
  have hst : s ≤ t := (show s < t from hs').le
  exact (H.killed hd hp hst).compare ((H'.killed hd' hp hst).scale hp (E c s)) hp hst
    (H.rate hd.le hp _) (fun r hr y => mul_nonneg (E_pos _ _).le (H'.diff_bounds hd'
      (hp.trans_le hr.1) y).1)
    (fun y => (H.diff_bounds hd hp y).2.trans
      (H'.lower hd' hp hc (fun r hr => hb r hr.1) y)) (h _ ⟨hp,hst⟩) _

lemma ordered_secants (hl : l ≤ L) (hr : l+d ≤ L+δ) (hl' : 0 ≤ l)
    (hd : 0 < δ) (hd' : 0 < d) (ht : 0 < t) (x) :
    diff a L δ f t x ≤ diff a l d f t x := by
  have H' : Input a l f := ⟨H.ha,hl',H.hf⟩
  suffices diff a L δ f t x ≤ exp 0 * diff a l d f t x by simpa using this
  apply H.compare_secant H' hd hd' ht _ x
  intro s hs
  apply Cost.of_le
  intro r h y
  have hp := hs.1.trans_le h.1
  exact slope_mono H.ha (H'.nn hp y) ((H'.bump hd'.le).nn hp y)
    (H'.order_strength hl hp y) ((H'.bump hd'.le).order_strength hr hp y)

lemma diff_tendsto (ht : 0 < t) (x) :
    Tendsto (fun h => diff a L h f t x) (𝓝[>] (0:ℝ)) (𝓝 (B a L f t x)) := by
  let S := {v | ∃ d > 0, diff a L d f t x = v}
  have hn : S.Nonempty := ⟨_,1,one_pos,rfl⟩
  have hb : BddAbove S := by
    refine ⟨K t x,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (H.diff_bounds hd ht x).2
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro z hz
    obtain ⟨_,⟨d,hd,rfl⟩,hz⟩ := (lt_csSup_iff hb hn).mp hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with y hy hy'
    exact hz.trans_le (H.ordered_secants le_rfl (add_le_add_right (show y < d from hy').le L)
      H.hL hd hy ht _)
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (le_csSup hb (show diff a L y f t x ∈ S from ⟨y,hy,rfl⟩)).trans_lt hz

lemma B_bounds (ht : 0 < t) (x) : B a L f t x ∈ Icc 0 (K t x) :=
  isClosed_Icc.mem_of_tendsto (H.diff_tendsto ht x)
    (by filter_upwards [self_mem_nhdsWithin] with d hd; exact H.diff_bounds hd ht x)

lemma increment_bound (hh : 0 < h) (ht : 0 < t) (x) :
    Y a (L+h) f t x - Y a L f t x ≤ h * (Form.Z/√t) :=
  (inv_mul_le_iff₀ hh).mp ((H.diff_bounds hh ht x).2.trans (K_bound ht x))

lemma left_derivative_bounds (hh : 0 < h) (hl : h ≤ L) (ht : 0 < t) (x) :
    diff a (L-h) h f t x ∈
      Icc (diff a L h f t x) (E (discrepancy a h) t * diff a L h f t x) := by
  have hs := sub_nonneg.mpr hl
  have H' : Input a (L-h) f := ⟨H.ha,hs,H.hf⟩
  refine ⟨H.ordered_secants (sub_le_self _ hh.le) (by linarith) hs hh hh ht _,?_⟩
  apply H'.compare_secant H hh hh ht _ x
  intro s hp
  let c := discrepancy a h
  have ha := zero_lt_one.trans H.ha.1
  have hZ := Form.Z_pos
  have hc : 0 ≤ c := by unfold c discrepancy; positivity
  refine ⟨fun r => c*(r+2*√r), k c,⟨?_,?_⟩,?_,?_⟩
  · intro r hr
    have hd : HasDerivAt (fun x : ℝ => √x) (1 / (2*√r)) r := by
      simpa using hasDerivAt_sqrt hr.ne'
    apply (((hasDerivAt_id' r).add (hd.const_mul 2)).const_mul c).congr_deriv
    unfold k size
    ring
  · intro r hr
    unfold k size
    have h₀ := (sqrt_pos_of_pos hr).ne'
    fun_prop (disch := assumption)
  · exact sub_le_self _ (mul_nonneg hc (by have := hp.1; positivity))
  · intro r hr y
    have h₁ := hp.1.trans_le hr.1
    have h₂ := sqrt_pos_of_pos h₁
    have hn := H'.up hh.le h₁ y
    have he := H'.increment_bound hh h₁ y
    rw [sub_add_cancel] at hn he
    unfold θrate
    rw [sub_add_cancel]
    apply (slope_cost H.ha (H'.nn h₁ y) (H.nn h₁ y) hn (H.up hh.le h₁ y)
      he (H.increment_bound hh h₁ y)).trans
    rw [k,show c = a*(h*Form.Z)^(a-1) from rfl,div_eq_mul_inv,← mul_assoc h,
      mul_rpow (by positivity) (by positivity),← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have hu : 1 ≤ size r := le_add_of_nonneg_right (inv_nonneg.mpr h₂.le)
    refine (rpow_le_rpow (inv_nonneg.mpr h₂.le)
      (show (√r)⁻¹ ≤ size r from le_add_of_nonneg_left zero_le_one)
      (sub_nonneg.mpr H.ha.1.le)).trans ?_
    simpa using rpow_le_rpow_of_exponent_le hu (show a-1 ≤ 1 by linarith [H.ha.2])

theorem differentiate (hL : 0 < L) (ht : 0 < t) (x) :
    HasDerivAt (fun m => Y a m f t x) (B a L f t x) L := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul]
  change Tendsto (fun h => diff a L h f t x) _ _
  have hh := (H.diff_tendsto ht x).comp tendsto_abs_nhdsNE_zero
  have he : Tendsto (fun h => E (discrepancy a |h|) t) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have h := (tendsto_abs_nhdsNE_zero (G := ℝ)).mono_right nhdsWithin_le_nhds
    have hd := (((h.mul_const Form.Z).rpow_const
      (Or.inr (sub_nonneg.mpr H.ha.1.le))).const_mul a).mul_const (t+2*√t)
    simpa only [E,discrepancy,zero_mul,zero_rpow (sub_pos.mpr H.ha.1).ne',mul_zero,exp_zero]
      using! hd.rexp
  have h₁ := he.mul hh
  rw [one_mul] at h₁
  have he' : ∀ᶠ h in 𝓝[≠] (0:ℝ), diff a L h f t x ∈
      Icc (diff a L |h| f t x) (E (discrepancy a |h|) t * diff a L |h| f t x) := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_abs_nhdsNE_zero.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL))]
      with h hn h'
    have hn' : h ≠ 0 := hn
    rcases hn'.lt_or_gt with hl|hl
    · have h₂ := H.left_derivative_bounds (abs_pos.mpr hn') (show |h| < L from h').le ht x
      have heq : diff a (L-|h|) |h| f t x = diff a L h f t x := by
        rw [abs_of_neg hl,diff,diff,sub_neg_eq_add,add_neg_cancel_right,inv_neg]
        ring
      rwa [heq] at h₂
    · rw [abs_of_pos hl]
      have hz := Form.Z_pos
      have ha := zero_lt_one.trans H.ha.1
      exact ⟨le_rfl,le_mul_of_one_le_left (H.diff_bounds hl ht _).1
        (one_le_exp_iff.mpr (by unfold discrepancy; positivity))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh h₁
    (he'.mono fun _ h => h.1) (he'.mono fun _ h => h.2)

end Input

#print axioms StableHeat.Mix.Input.differentiate
#print axioms StableHeat.Mix.Input.B_bounds

end StableHeat.Mix
