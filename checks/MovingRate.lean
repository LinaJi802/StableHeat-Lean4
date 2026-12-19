import checks.RelativeDrift

/-! Equation (4.15) at the level of the compensated drift operator,
including the clock factor r and the coefficient 8/9. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def moving (a b δ t r x : ℝ) := zoom a r x (enlarged a b δ t)
def lossRate (a C b t : ℝ) := 8/9 * ceilingRate a C b t

lemma moving_eq (hr : 0 < r) (hh : 0 < h) (a b δ x : ℝ) :
    moving a b δ (log (r/h)) r x =
      zoom a h x (functionV a (plusTest a b δ) (r/h-1)) := by
  funext y
  have hu := div_pos hr hh
  have hp := rpow_pos_of_pos hr (p a)
  have hn := sqrt_pos_of_pos hr
  have hl := sqrt_pos_of_pos hh
  rw [moving,zoom,zoom,enlarged,← sqrt_clock,exp_log hu,sqrt_div hr.le,mul_comm (p a),
    exp_mul,exp_log hu,div_rpow hr.le hh.le,rpow_neg hr.le,rpow_neg hh.le,
    coord,coord,show √r/√h*((y-x)/√r) = (y-x)/√h by field_simp]
  field_simp

lemma enlarged_data (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hd : 0 < δ) (t) :
    Data (enlarged a b δ t) := by
  have he := (plus_data ha hb.le hd).sol ha (exp t-1)
  obtain ⟨B,hB⟩ := he.bound
  have hf : Data (fun x => functionV a (plusTest a b δ) (exp t-1) (exp (t/2)*x)) :=
    ⟨⟨he.meas.comp (measurable_const.mul measurable_id),B,fun _ => hB _⟩,fun _ => he.nn _⟩
  exact hf.scale (exp_pos _).le

lemma moving_size (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hd : 0 < δ) (hr : 0 < r)
    (hu : ∀ z, enlarged a b δ t z ^ (1/p a) ≤ ceilingRate a C b t) (x y) :
    r*(moving a b δ t r x y^(a-1)-infiniteTest a r x y^(a-1)) ≤ ceilingRate a C b t := by
  have hv := (infinite_data ha hr x).nn y
  have hn := (enlarged_data ha hb hd t).nn (coord r x y)
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg hv (a-1))) hr.le).trans
  rw [moving,zoom,mul_rpow (rpow_pos_of_pos hr _).le hn,← rpow_mul hr.le,
    neg_mul,p_mul ha.1,rpow_neg_one,mul_inv_cancel_left₀ hr.ne',← p_recip]
  exact hu _

theorem gh (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ C > 0, ∀ b > exp 1, ∀ t ≥ 0, ∀ r > 0, ∀ x, ∀ f g, Scene f g →
      let V := infiniteTest a r x
      let W := moving a b δ t r x
      let D := spread V f g
      0 < D →
      Integrable (hJump a (8/9) D V W f g) (marks a) ∧
      hDrift a (8/9) D r V W f g ∈ Icc (-(lossRate a C b t)*hValue V W g) 0 := by
  obtain ⟨C,hC,_,_,hu⟩ := gw ha hd
  refine ⟨C,hC,fun b hb t ht r hr x f g S hD => ?_⟩
  have hp := (exp_pos _).trans hb
  have hw := zoom_data (enlarged_data ha hp hd.1 t) hr a x
  have he (y) : infiniteTest a r x y ≤ moving a b δ t r x y :=
    mul_le_mul_of_nonneg_left (enlarged_ge ha hp.le hd.1 ht (coord r x y)) (rpow_pos_of_pos hr _).le
  exact hDrift_leak S ha (infinite_data ha hr x) hw he rfl hD
    (show (0:ℝ) ≤ 8/9 by norm_num) hr (moving_size ha hp hd.1 hr ((hu b hb).2 _ ht) x)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.moving_eq
#print axioms StableHeat.Growth.Sampling.gh
