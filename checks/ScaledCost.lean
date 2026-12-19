import checks.BandFloor


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma mark_pushforward (hc : 0 < c) (a : ℝ) :
    (nu a).map (fun z => c*z) = ENNReal.ofReal (c^a) • nu a := by
  refine (Measure.ext_iff_lintegral _).mpr fun f hf => ?_
  rw [lintegral_map hf (show Measurable (fun z => c*z) by fun_prop),lintegral_smul_measure,smul_eq_mul,
    Levy.dilate hc a hf,←mul_assoc,← ENNReal.ofReal_mul (rpow_nonneg hc.le _),
    ←rpow_add hc,add_neg_cancel,rpow_zero,ENNReal.ofReal_one,one_mul]

def costFactor (a : ℝ) := ∫ z, quadratic z ∂nu a

lemma scaled_quad_int (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c) :
    Integrable (fun z => quadratic (c*z)) (nu a) := by
  have hm : Measurable (fun z => quadratic (c*z)) := by unfold quadratic; fun_prop
  refine ((Ito.κ_int ha hc).const_mul 16).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  have h := mul_nonneg hc hz.le
  rw [Real.norm_eq_abs,abs_of_nonneg (quad_nn h)]
  exact (quad_cost h).1.trans (Ito.cost_κ h)

lemma scaled_quad (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c) :
    (∫ z, quadratic (c*z) ∂nu a) = costFactor a * c^a := by
  rcases eq_or_lt_of_le hc with h|h
  · subst c
    simp [quadratic, zero_rpow (zero_lt_one.trans ha.1).ne']
  have hm : Measurable (fun z => c*z) := by fun_prop
  have hq : Measurable quadratic := by unfold quadratic; fun_prop
  rw [← integral_map hm.aemeasurable hq.aestronglyMeasurable,
    mark_pushforward h,integral_smul_measure,ENNReal.toReal_ofReal (rpow_nonneg h.le _),
    smul_eq_mul,mul_comm,costFactor]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.mark_pushforward
#print axioms StableHeat.Growth.Sampling.scaled_quad_int
#print axioms StableHeat.Growth.Sampling.scaled_quad

