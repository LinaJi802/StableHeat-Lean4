import StableHeat.Motion.Order

/-! Time-dependent integrating factors and free propagation. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


namespace Segment

lemma multiply (h : Segment s T u F) (hs : 0 < s) (hf : Amplitude f g) :
    Segment s T (fun r y => f r * u r y)
      (fun r y => g r * u r y + f r * F r y) := by
  refine ⟨fun _ hr => (h.bb _ hr).scale _,?_,
    fun _ hr => ((h.bb _ hr).scale _).add ((h.source _ hr).scale _),?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := h.bound
    obtain ⟨B,hB,hB'⟩ := bound_on (f := f) (s := s) (t := T)
      (fun _ hr => (hf.cont_b (hs.trans_le hr.1)).continuousWithinAt)
    refine ⟨B*C,mul_nonneg hB hC,fun r hr x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hB' _ hr) (hc _ hr x) (abs_nonneg _) hB
  · intro b t hb hbt ht x
    apply ((hf.ac (hs.trans_le hb) hbt).fun_mul (h.ac hb hbt ht x)).congr
    exact fun _ _ => (P_scale _ _ _ _).symm
  · intro b t hb hbt ht x
    filter_upwards [h.diff hb hbt ht x,ae_restrict_mem measurableSet_Ioo] with r hr hm
    have hp := Icc_subset_Icc hb ht (Ioo_subset_Icc_self hm)
    apply (((hf.diff _ (hs.trans_le hp.1)).mul hr).congr_of_eventuallyEq ?_).congr_deriv
    · rw [back,back,back,P_add ((h.bb _ hp).scale _) ((h.source _ hp).scale _),P_scale,P_scale]
    · exact .of_forall fun z => P_scale _ _ _ _

lemma scale (h : Segment s T u F) (hs : 0 < s) (C : ℝ) :
    Segment s T (fun r y => C * u r y) (fun r y => C * F r y) := by
  have hc : Amplitude (fun _ => C) (fun _ => 0) :=
    ⟨fun r _ => hasDerivAt_const _ _,fun _ _ => continuousAt_const⟩
  simpa only [zero_mul,zero_add] using h.multiply hs hc

lemma add (h : Segment s T u F) (k : Segment s T v G) (hs : 0 < s) :
    Segment s T (fun r y => u r y + v r y) (fun r y => F r y + G r y) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using h.sub (k.scale hs (-1))

def heat (s : ℝ) (f : ℝ → ℝ) (r : ℝ) := P (r-s) f

@[simp] lemma heat_start (s f) : heat s f s = f := by funext x; simp [heat]

lemma free (s T : ℝ) (hf : BB f) : Segment s T (heat s f) (fun _ _ => 0) := by
  have he {t b r : ℝ} (hb : s ≤ b) (hr : r ∈ Icc b t) (x) :
      back (heat s f) t x r = P (t-s) f x := by
    rw [back,heat,semigroup hf (sub_nonneg.mpr hr.2) (sub_nonneg.mpr (hb.trans hr.1)),
      show t-r+(r-s) = t-s by ring]
  refine ⟨fun _ _ => hf.propagate _,?_,fun _ _ => BB.const _,?_,?_⟩
  · obtain ⟨C,hC⟩ := hf.bound
    exact ⟨C,(abs_nonneg _).trans (hC 0),fun r _ x => P_bound hC _ _⟩
  · intro b t hb hbt ht x
    have hc : AbsolutelyContinuousOnInterval (fun _ => P (t-s) f x) b t :=
      ac_of_bounded_derivative (C := 0) hbt continuousOn_const
        (fun r _ => hasDerivAt_const r _) (fun _ _ => by simp)
    apply hc.congr
    rw [uIcc_of_le hbt]
    exact fun r hr => (he hb hr x).symm
  · intro b t hb hbt ht x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [show back (fun _ _ => 0) t x r = 0 from P_const _ _ _]
    apply (hasDerivAt_const r (P (t-s) f x)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
    exact he hb (Ioo_subset_Icc_self hz) _

end Segment

def Killed (s T : ℝ) (W u : SpaceTime) :=
  Segment s T u (fun r y => -(W r y*u r y))

namespace Killed

lemma seg (h : Killed s T W u) : Segment s T u (fun r y => -(W r y*u r y)) := h
lemma restrict (h : Killed s T W u) (hs : s ≤ b) (ht : t ≤ T) : Killed b t W u :=
  h.seg.restrict hs ht
lemma sub (h : Killed s T W u) (k : Killed s T W v) :
    Killed s T W (fun r y => u r y - v r y) :=
  (h.seg.sub k.seg).congr (by intros; ring)
lemma scale (h : Killed s T W u) (hs : 0 < s) (C) :
    Killed s T W (fun r y => C * u r y) :=
  (h.seg.scale hs C).congr (by intros; ring)
lemma add (h : Killed s T W u) (k : Killed s T W v) (hs : 0 < s) :
    Killed s T W (fun r y => u r y + v r y) :=
  (h.seg.add k.seg hs).congr (by intros; ring)

end Killed
end StableHeat.Mix
