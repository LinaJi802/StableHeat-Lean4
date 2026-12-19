import checks.MarkMajorization

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem v_square_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hD : 0 < D) (x) :
    let V := infiniteTest a r x
    regular a V f g (vSquare D) ∧
    (∫ q, field a V f g (vSquare D) q ∂dI a r) ≤
      4*(U a r V g + PiD D V f g (potential a r x)) := by
  let V := infiniteTest a r x
  have hv := infinite_data ha hr x
  have hi := (S.low.integral (power_data hv (zero_le_one.trans ha.1.le)).toBB).const_mul (a*(a-1))
  have hj := (psi_int S ha hv D).const_mul 4
  have hm : Measurable (field a V f g (vSquare D)) :=
    mark_field S hv a (by unfold vSquare; fun_prop)
  have hh := dominated_sites hr.le hm (hi.add hj)
  have he : regular a V f g (vSquare D) ∧
      (∫ q, field a V f g (vSquare D) q ∂dI a r) ≤
        r * ∫ y, a*(a-1)*(g y * source a V y) + 4*psi a D V f g y := by
    apply hh
    filter_upwards [S.order] with y hy
    have hn := bg_nn S hv a y
    have hp := dx_nn S ha hv hy
    have ht := v_square_local ha hD hn hp
    refine ⟨?_,?_,?_⟩
    · simp only [field]; exact ht.1
    · filter_upwards [Levy.ae_pos a] with z hz
      simp only [field,vSquare]
      positivity
    · simp only [bySite,field,Pi.add_apply]
      refine ht.2.trans ?_
      rw [bg_power S ha hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mixed ha.1 (S.low.nn y) hy (hv.nn y) hD) (by norm_num))
  refine ⟨he.1,he.2.trans ?_⟩
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,mul_add,
    mul_left_comm r 4,pi_eq ha hr, mul_left_comm r,← pair,← U]
  have hu : 0 ≤ U a r V g := mul_nonneg hr.le
    (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  have hb : a*(a-1) ≤ 4 := by nlinarith [ha.1,ha.2]
  dsimp only [V] at *
  linarith only [mul_le_mul_of_nonneg_right hb hu]

theorem w_square_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    regular a V f g (wSquare D) ∧ Integrable logSquare (nu a) ∧
    (∫ q, field a V f g (wSquare D) q ∂dI a r) ≤
      Istar a D r V f g * (∫ l, (1+l)*log (1+l)^2 ∂nu a) := by
  have hm : Measurable (field a V f g (wSquare D)) :=
    mark_field S hv a (by unfold wSquare logSquare boost; fun_prop)
  have hi := (star_int S ha hv hD).mul_const (logConstant a)
  have hh : regular a V f g (wSquare D) ∧
      (∫ q, field a V f g (wSquare D) q ∂dI a r) ≤
      r * ∫ y, star a D V f g y * logConstant a := by
    apply dominated_sites hr hm hi
    filter_upwards [S.order] with y hy
    have hn := bg_nn S hv a y
    have hp := dx_nn S ha hv hy
    have ht := w_square_local ha hD hn hp
    refine ⟨?_,?_,?_⟩
    · simp only [field]; exact ht.1
    · filter_upwards [Levy.ae_pos a] with z hz
      exact mul_nonneg (exp_pos _).le (logSquare_nn (boost_bound hD hp hz.le).1)
    · simp only [bySite,field,star]; exact ht.2
  refine ⟨hh.1,log_int ha,hh.2.trans_eq ?_⟩
  rw [integral_mul_const,Istar,← mul_assoc]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.v_square_full
#print axioms StableHeat.Growth.Sampling.w_square_full

