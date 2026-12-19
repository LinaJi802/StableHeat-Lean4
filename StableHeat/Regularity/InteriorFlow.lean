import StableHeat.Regularity.Entrance
import StableHeat.Regularity.Absorption

/-! Restart the monotone limit using Gaussian domination. This gives classical regularity at positive times before any decay estimate. -/
noncomputable section
namespace StableHeat.Entrance
open Set Real MeasureTheory Filter Topology Heat
variable {a t s x y L A B R : ℝ} {f g : ℝ → ℝ} (P : Profile a)

lemma smoothed_limit (he : Function.Even P.F) (hs : 0 < s) (t x) :
    Tendsto (fun n : ℕ => Heat.P t (pointV a n s) x) atTop (𝓝 (Heat.P t (U a s) x)) := by
  let V := fun (n : ℕ) y => pointV a n s (x+√t*y)
  apply tendsto_integral_of_dominated_convergence (F:=V) (fun y => U a s (x+√t*y))
  · intro n
    exact ((pointV_data P.range_a (Nat.cast_nonneg n) hs).integral t x).aestronglyMeasurable
  · exact (U_data P he hs).integral _ _
  · intro n
    filter_upwards with y
    dsimp only [V]
    rw [Real.norm_eq_abs,abs_of_nonneg ((point_mild P.range_a (Nat.cast_nonneg n)).nn _ hs _)]
    exact le_U P he (Nat.cast_nonneg n) hs _
  filter_upwards with y
  exact (tendsto_U P he hs _).comp tendsto_natCast_atTop_atTop

theorem U_flow (he : Function.Even P.F) (hs : 0 < s) (hst : s < t) :
    U a t = functionV a (U a s) (t-s) := by
  ext x
  have hd := U_data P he hs
  have hh : Tendsto (fun n : ℕ => pointV a n t x) atTop (𝓝 (U a t x)) :=
    (tendsto_U P he (hs.trans hst) x).comp tendsto_natCast_atTop_atTop
  have hb := (smoothed_limit P he hs (t-s) x).const_sub (Heat.P (t-s) (U a s) x)
  have hl := (hh.sub_const (functionV a (U a s) (t-s) x)).abs
  have h : |U a t x - functionV a (U a s) (t-s) x| ≤ 0 := by
    rw [← sub_self (Heat.P (t-s) (U a s) x)]
    refine le_of_tendsto_of_tendsto hl hb (Eventually.of_forall fun n => ?_)
    have hn := Nat.cast_nonneg (α:=ℝ) n
    have hq := pointV_data P.range_a hn hs
    have hw := point_flow P.range_a hn hs (sub_pos.mpr hst)
    rw [sub_add_cancel] at hw
    dsimp only
    rw [← hw,abs_sub_comm]
    have hc := hd.distance hq P.range_a (t-s) x
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (le_U P he hn hs _)),
      P_sub hd.toBB hq.toBB] at hc
    exact hc
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

lemma U_regular (he : Function.Even P.F) (ht : 0 < t) (x) :
    DifferentiableAt ℝ (U a t) x ∧ DifferentiableAt ℝ (deriv (U a t)) x ∧
    HasDerivAt (fun r => U a r x) (1/2 * deriv (deriv (U a t)) x - U a t x ^ a) t := by
  have hs := half_pos ht
  have hl := half_lt_self ht
  have hv := (Smoothing.absorption (U_data P he hs) P.range_a).2
  have hu := U_flow P he hs hl
  rw [hu]
  refine ⟨hv.dx _ (sub_pos.mpr hl) x,hv.dxx _ (sub_pos.mpr hl) x,?_⟩
  have hd := (hv.dt _ (sub_pos.mpr hl) x).comp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl] with r hr
  exact congrFun (U_flow P he hs hr) x

end StableHeat.Entrance
