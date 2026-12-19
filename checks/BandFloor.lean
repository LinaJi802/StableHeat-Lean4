import checks.GapIntegrand
import checks.IntensityBand


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma boost_floor (hD : 0 < D) (hu : D ≤ 1) (hz : 1 ≤ x/D*z) :
    exp (-1) ≤ boost D x z := by
  have hh : D ≤ x*z := by rwa [div_mul_eq_mul_div,one_le_div hD] at hz
  have he := exp_le_exp.mpr (neg_le_neg hh)
  refine (exp_le_exp.mpr (neg_le_neg hu)).trans ?_
  rw [boost,le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hD)),mul_sub,
    ← exp_add,neg_add_cancel,exp_zero,mul_one]
  exact sub_le_sub_left he _

lemma paper_floor : (1-exp (-1))/(exp 1 - 1) = exp (-1) := by
  rw [div_eq_iff (sub_pos.mpr (one_lt_exp_iff.mpr one_pos)).ne',mul_sub,
    ← exp_add,neg_add_cancel,exp_zero,mul_one]

lemma slab_condition (hD : 0 < D) (hu : D ≤ 1) (hi : 2*v ≤ x/D)
    (hz : 0 ≤ z) (hl : 1 ≤ x/D*z) (hr : x/D*z ≤ 2) :
    v*z ≤ 1 ∧ (1-exp (-1))/(exp 1 - 1) ≤ boost D x z := by
  rw [paper_floor]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hi hz, hr],boost_floor hD hu hl⟩

def slabCost (k : ℝ) := exp (-k)*(exp (-1)^2/3)
lemma slabCost_pos (k : ℝ) : 0 < slabCost k := by unfold slabCost; positivity

lemma slab_lower (hD : 0 < D) (hv : v*z ≤ k) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hw : exp (-1) ≤ boost D x z) (hr : x/D*z ≤ 2) :
    slabCost k ≤ density D v x z := by
  have hb := boost_bound hD hx hz
  have hh : 1+boost D x z ≤ 3 := by linarith only [hb.2,hr]
  unfold slabCost density quadratic
  refine mul_le_mul (exp_le_exp.mpr (neg_le_neg hv)) ?_ (by positivity) (exp_pos _).le
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hw 2) (by norm_num : (0:ℝ) ≤ 3)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hb.1]) hh)

lemma slab_integral (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hi : ∀ z, 0 ≤ z → 1 ≤ x/D*z → x/D*z ≤ 2 → slabCost k ≤ density D v x z) :
    (unitPrice a * slabCost k) * (x/D)^a ≤ costRate a D v x := by
  rcases eq_or_lt_of_le hx with hh | hh
  · subst x
    rw [zero_div,zero_rpow (zero_lt_one.trans ha.1).ne',mul_zero]
    exact (rate_bound ha hD hv le_rfl).1
  have hc := div_pos hh hD
  have hm := bandRange_mass ha hc
  have hq : MeasurableSet (bandRange (x/D)) := measurableSet_Ioc
  have h : Integrable ((bandRange (x/D)).indicator fun _ : ℝ => slabCost k) (nu a) :=
    (integrableOn_const hm.2.ne).integrable_indicator hq
  have he : ((bandRange (x/D)).indicator fun _ : ℝ => slabCost k) ≤ᵐ[nu a] density D v x := by
    filter_upwards [Levy.ae_pos a] with z hp
    by_cases hz : z ∈ bandRange (x/D)
    · rw [indicator_of_mem hz]
      have hh := (bandRange_iff hc).mp hz
      exact hi z hp.le hh.1.le hh.2
    · rw [indicator_of_notMem hz]
      exact (density_bound hD hv hx hp.le).1
  have ht := integral_mono_ae h (density_int ha hD hv hx) he
  rw [integral_indicator hq,setIntegral_const,smul_eq_mul,hm.1] at ht
  exact (show unitPrice a * slabCost k * (x/D)^a = _ from mul_right_comm _ _ _).le.trans ht

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.boost_floor
#print axioms StableHeat.Growth.Sampling.slab_condition
#print axioms StableHeat.Growth.Sampling.slab_lower
#print axioms StableHeat.Growth.Sampling.slab_integral

