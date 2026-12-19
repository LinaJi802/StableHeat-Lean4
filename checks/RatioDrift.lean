import checks.QuotientMark

/-! Compensation and covariance estimate of (4.12), for a general
nonnegative observable with bounded F-weighted profile. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def ratioJump (a b D : ℝ) (V f g A : ℝ → ℝ) (q : ℝ × ℝ) :=
  let v := bg a V g q.1
  let u := dx a V f g q.1
  let c := u/D*q.2
  (A q.1 - PiD D V f g A) * c * (tilt b D v u q.2/(1+c)-1)

lemma ratioJump_eq (a b D V f g A) :
    ratioJump a b D V f g A = (fun q => PiD D V f g A * field a V f g (penalty b D) q) -
      scaledField a V f g A (penalty b D) := by
  funext q
  simp only [ratioJump,field,penalty,scaledField,Pi.sub_apply]
  ring

lemma ratio_integral (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => V y*A y)) (hr : 0 ≤ r) :
    Integrable (ratioJump a b D V f g A) (marks a) ∧
      r * (∫ q, ratioJump a b D V f g A q ∂marks a) ≤
        PiD D V f g A * full a r V f g (penalty b D) := by
  have hi := penalty_regular S ha hb hv hD
  have hj := penalty_weighted S ha hb hv hD hA hAn hVA
  have hn : 0 ≤ ∫ q, scaledField a V f g A (penalty b D) q ∂marks a := by
    apply integral_nonneg_of_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.order,
      Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with q hy hz
    exact mul_nonneg (hAn _) (penalty_bound hb.2 hD (bg_nn S hv a _)
      (dx_nn S ha hv hy) hz.le hb.1).1
  unfold regular at hi
  rw [ratioJump_eq,integral_sub' (hi.const_mul _) hj,integral_const_mul,full,mul_left_comm (PiD ..)]
  exact ⟨(hi.const_mul _).sub hj,mul_le_mul_of_nonneg_left (sub_le_self _ hn) hr⟩

lemma ratio_nn (S : Scene f g) (hv : Data V) (hD : 0 < D) (hAn : ∀ y, 0 ≤ A y) :
    0 ≤ PiD D V f g A :=
  div_nonneg (integral_nonneg_of_ae (S.order.mono fun y hy =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) (hv.nn y)) (hAn y))) hD.le

lemma ratio_power_le (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hAn : ∀ y, 0 ≤ A y) (hVA : Data (fun y => V y*A y)) (r x) :
    PiD D V f g (fun y => potential a r x y * A y) ≤ p a * PiD D V f g A := by
  have hi : Integrable (fun y => excess V f g y * A y) := by
    refine (excess_int S hVA).1.congr (ae_of_all _ fun y => ?_)
    dsimp only [excess]; ring
  rw [PiD,PiD,← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono_of_nonneg ?_ (hi.const_mul _) ?_) hD.le
  · filter_upwards [S.order] with y hy
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) (hv.nn _))
      (mul_nonneg (potential_bound ha r x y).1 (hAn y))
  · filter_upwards [S.order] with y hy
    have hn : 0 ≤ excess V f g y := mul_nonneg (sub_nonneg.mpr hy) (hv.nn _)
    rw [mul_left_comm (p a)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (potential_bound ha r x y).2 (hAn y)) hn

def ratioConstant (a : ℝ) := p a + (comparison a+1)*p a*quadConstant a

lemma ratioConstant_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < ratioConstant a := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have ht := pos ha
  have hn := quadConstant_nn a
  unfold ratioConstant
  positivity

lemma star_control (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let V := infiniteTest a r x
    p a + Istar a D r V f g * quadConstant a ≤ ratioConstant a*(1+J a D r V f g) := by
  have hv := infinite_data ha hr x
  have hj := J_nn S ha hv hD hr.le
  have hc := (gcost S ha hr he hD).2.2.2.2 hu
  have hp := one_lt_p ha
  have hf := pos ha
  have h₁ : J a D r (infiniteTest a r x) f g + PiD D (infiniteTest a r x) f g (potential a r x)
      ≤ p a * (1+J a D r (infiniteTest a r x) f g) := by
    nlinarith only [hj,hp,(pi_bound S ha hr he hD).2]
  have h₂ := mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) (quadConstant_nn a)
  dsimp only [ratioConstant]
  linarith only [h₂,mul_nonneg (zero_le_one.trans hp.le) hj]

/-- This is the sum of the covariance and compensated jump term.
The function A_F contributes separately. -/
theorem ratio_error (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1)
    (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    let m := PiD D V f g A
    let W := potential a r x
    Integrable (ratioJump a b D V f g A) (marks a) ∧
    PiD D V f g (fun y => W y*A y) - m*PiD D V f g W +
      r * (∫ q, ratioJump a b D V f g A q ∂marks a) ≤
      ratioConstant a * (1 + J a D r V f g)*m := by
  have hv := infinite_data ha hr x
  have hn := ratio_nn S hv hD hAn
  have h₁ := ratio_power_le S ha hv hD hAn hVA r x
  have h₂ := mul_le_mul_of_nonneg_left (penalty_full S ha hb hr hD x) hn
  have h₃ := mul_le_mul_of_nonneg_right (star_control S ha hr he hD hu) hn
  obtain ⟨hi,h₄⟩ := ratio_integral S ha hb hv hD hA hAn hVA hr.le
  refine ⟨hi,?_⟩
  linarith only [h₁,h₂,h₃,h₄]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ratio_error

