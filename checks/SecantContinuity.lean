import checks.SecantUpper

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
variable (H : Input a L f)
include H

lemma Input.B_pos (ht : 0 < t) (x) : 0 < B a L f t x := by
  obtain ⟨c,hc,hb⟩ := H.cap zero_le_one
  have hh := (K_pos ht x).trans_le (H.lower one_pos ht hc (fun r hr => hb r hr.1) x)
  exact (pos_of_mul_pos_right hh (E_pos _ _).le).trans_le (H.secant_right one_pos ht x)

lemma Input.Y_pos (hL : 0 < L) (ht : 0 < t) (x) : 0 < Y a L f t x :=
  (mul_pos hL (H.B_pos ht x)).trans_le (H.derivative_le hL ht _)

lemma Input.Y_cont (ht : 0 < t) (x) : ContinuousAt (Function.uncurry (Y a L f)) (t,x) :=
  (mild_classical H.ha H.raw H.mild).cont t ht x

lemma Input.diff_cont (hd : 0 ≤ d) (ht : 0 < t) (x) :
    ContinuousAt (Function.uncurry (diff a L d f)) (t,x) :=
  continuousAt_const.mul (((H.bump hd).Y_cont ht x).sub (H.Y_cont ht x))

lemma Input.B_cont (hL : 0 < L) (ht : 0 < t) (x) :
    ContinuousAt (Function.uncurry (B a L f)) (t,x) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d,h,h'⟩ := (((H.diff_tendsto ht x).eventually (lt_mem_nhds hb)).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    have hd : 0 < d := h'
    filter_upwards [(H.diff_cont hd.le ht x).eventually (lt_mem_nhds h),
      continuousAt_fst.eventually (lt_mem_nhds ht)] with z hz hz'
    exact hz.trans_le (H.secant_right hd hz' z.2)
  intro b hb
  obtain ⟨d,h,h',h''⟩ := (((H.left_limit hL ht x).eventually (gt_mem_nhds hb)).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL))))).exists
  have hd : 0 < d := h'
  have hs : d ≤ L := (show d < L from h'').le
  have H' : Input a (L-d) f := ⟨H.ha,sub_nonneg.mpr hs,H.hf⟩
  filter_upwards [(H'.diff_cont hd.le ht x).eventually (gt_mem_nhds h),
    continuousAt_fst.eventually (lt_mem_nhds ht)] with z hz hz'
  exact (H.secant_left hd hs hz' z.2).trans_lt hz

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.B_pos
#print axioms StableHeat.Mix.Input.Y_pos
#print axioms StableHeat.Mix.Input.B_cont

