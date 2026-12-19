import StableHeat.Heat.Source

/-! A fixed terminal time converts the mild equation into a scalar primitive. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology
variable {Q F u : SpaceTime} {s r t : ℝ} {h : ℝ → ℝ}

namespace Control
variable (hF : Control F Q h) (hQ : Free Q)
include hF hQ

lemma through (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t) (x) :
    P (t-r) (fun y => |back F r y s|) x ≤ h s * Q t x := by
  have bb := (hF.bb hQ hs).propagate (r-s)
  have e := P_mono bb.norm ((hQ.bb (hs.trans_le hsr)).scale (h s))
    (hF.bound_back hQ hs hsr) (t-r) x
  rw [P_scale,hQ.advance (hs.trans_le hsr) hrt] at e
  exact e

lemma swap (hh : Rate h) (hr : 0 < r) (hrt : r ≤ t) (x) :
    Integrable (fun z : ℝ × ℝ => back F r (x+√(t-r)*z.1) z.2)
      (Form.m.prod (volume.restrict (Ioc 0 r))) := by
  let g (z : ℝ × ℝ) := back F r (x+√(t-r)*z.1) z.2
  have hm : Measurable g := (joint_back hF.meas).comp
    (show Measurable (fun z : ℝ × ℝ => ((r,x+√(t-r)*z.1),z.2)) from by fun_prop)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((hF.bb hQ hs.1).propagate (r-s)).integral _ _
  · have hm' : Measurable (fun s => ∫ y, ‖g (y,s)‖ ∂Form.m) :=
      param_integral (hm.comp measurable_swap).norm
    apply ((hh.set hr).mul_const (Q t x)).mono' hm'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs]
    exact hF.through hQ hs.1 hs.2 hrt _

theorem transport (hh : Rate h) (hr : 0 < r) (hrt : r ≤ t) (x) :
    P (t-r) (J F r) x = ∫ s in 0..r, back F t x s := by
  rw [intervalIntegral.integral_of_le hr.le]
  unfold P J
  rw [integral_integral_swap (hF.swap hQ hh hr hrt x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have e := semigroup (hF.bb hQ hs.1) (sub_nonneg.mpr hrt) (sub_nonneg.mpr hs.2) x
  rw [show t-r+(r-s) = t-s by ring] at e
  exact e

end Control

/-- Q is the free evolution from the initial datum, F the signed source. -/
def Evolves (Q F u : SpaceTime) := ∀ t > 0, ∀ x, u t x = Q t x + J F t x

lemma Evolves.transport (hu : Evolves Q F u) (hQ : Free Q) (hF : Control F Q h) (hh : Rate h)
    (hr : 0 < r) (hrt : r ≤ t) (x) :
    back u t x r = Q t x + ∫ s in 0..r, back F t x s := by
  have eq : u r = fun x => Q r x + J F r x := funext (hu _ hr)
  rw [back,eq,P_add (hQ.bb hr) (hF.J_bb hQ hh hr),hQ.advance hr hrt,
    hF.transport hQ hh hr hrt]

lemma Evolves.restart (hu : Evolves Q F u) (hQ : Free Q) (hF : Control F Q h) (hh : Rate h)
    (hr : 0 < r) (hrt : r ≤ t) (x) :
    u t x = back u t x r + ∫ s in r..t, back F t x s := by
  have ht := hr.trans_le hrt
  have hi := hF.back_interval hQ hh ht x
  rw [hu t ht x,J_eq _ _ ht.le,hu.transport hQ hF hh hr hrt,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals]
  · exact hi.mono_set (by
      rw [uIcc_of_le hr.le,uIcc_of_le ht.le]
      exact Icc_subset_Icc_right hrt)
  · exact hi.mono_set (by
      rw [uIcc_of_le hrt,uIcc_of_le ht.le]
      exact Icc_subset_Icc_left hr.le)

end StableHeat.Heat
