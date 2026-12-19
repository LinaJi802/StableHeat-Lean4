import checks.ReverseSimilarity
import checks.SurchargeWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def spatialCharge (a b δ t r x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  portion a f g y * ((enlarged a b δ t (coord r x y))^(1/p a)-potential a r x y)

lemma spatial_charge_eq (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b)
    (hd : 0 < δ) (hr : 0 < r) (D t x f g) :
    let V := infiniteTest a r x
    let W := moving a b δ t r x
    r*PiD D V f g (differenceWeight a V W f g) =
      PiD D V f g (spatialCharge a b δ t r x f g) := by
  dsimp only
  have he (y) : r*(moving a b δ t r x y)^(a-1) =
      enlarged a b δ t (coord r x y)^(1/p a) := by
    rw [moving,zoom,factor_power ha.1 hr ((enlarged_data ha hb hd t).nn _),
      mul_div_cancel₀ _ hr.ne',p_recip]
  rw [PiD,PiD,← mul_div_assoc,← integral_const_mul]
  refine congrArg (· / D) (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [spatialCharge,← he y,← scaled ha hr,differenceWeight]
  ring

theorem surcharge_chain (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hd : 0 < δ) (hr : 0 < r) (ht : 0 ≤ t)
    (hu : ∀ z, enlarged a b δ t z ^ (1/p a) ≤ ceilingRate a C b t)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    let W := moving a b δ t r x
    let P := PiD D V f g (spatialCharge a b δ t r x f g)
    Integrable (linearSurcharge a D V W f g) (marks a) ∧
    (∫ q, surcharge a D V W f g q ∂dI a r) ≤ (∫ q, linearSurcharge a D V W f g q ∂dI a r) ∧
    (∫ q, linearSurcharge a D V W f g q ∂dI a r) = P ∧ P ≤ ceilingRate a C b t := by
  have hv := infinite_data ha hr x
  have hw := zoom_data (enlarged_data ha hb hd t) hr a x
  have hh (y) : infiniteTest a r x y ≤ moving a b δ t r x y :=
    mul_le_mul_of_nonneg_left (enlarged_ge ha hb.le hd ht (coord r x y)) (rpow_pos_of_pos hr _).le
  have hu' (y) := (le_div_iff₀' hr).mpr (moving_size ha hb hd hr hu x y)
  obtain ⟨hi,h₁,h₂⟩ := linear_surcharge_mean S ha hv hw hh he hD hu'
  have hj := (surcharge_bound S ha hv hw hh he hD hu').1
  dsimp only
  rw [dI,integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hr.le,
    smul_eq_mul,smul_eq_mul,← spatial_charge_eq ha hb hd hr]
  refine ⟨hi,mul_le_mul_of_nonneg_left (integral_mono_ae hj hi ?_) hr.le,
    congrArg (r*·) h₁,(le_div_iff₀' hr).mp h₂⟩
  filter_upwards [ordered_marks S a] with q hq
  exact (extra_major hD (dx_nn S ha hv hq.1)
    (mul_le_mul_of_nonneg_right (hh q.1) (root_nonneg a (S.low.nn q.1))) hq.2.le).2

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.spatial_charge_eq
#print axioms StableHeat.Growth.Sampling.surcharge_chain

