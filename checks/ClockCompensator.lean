import checks.LogViaCovariance
import checks.BackgroundMoment

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def dIH (a b D r : ℝ) (V f g : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (dI a r).withDensity (fun q => ENNReal.ofReal (field a V f g (tilt b D) q))

theorem under_tilt (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hv : Data V) (hD : 0 < D)
    {H : ℝ × ℝ → ℝ}
    (hi : Integrable (fun q => field a V f g (tilt b D) q * H q) (marks a)) :
    Integrable H (dIH a b D r V f g) ∧
    (∫ q, H q ∂dIH a b D r V f g) =
      r * ∫ q, field a V f g (tilt b D) q * H q ∂marks a := by
  let K := field a V f g (tilt b D)
  have hm : Measurable K := mark_field S hv a (by unfold tilt boost; fun_prop)
  have hf : ∀ᵐ q ∂dI a r, ENNReal.ofReal (K q) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hp : ∀ᵐ q ∂dI a r, 0 ≤ K q := by
    refine Measure.ae_smul_measure ?_ (ENNReal.ofReal r)
    filter_upwards [ordered_marks S a] with q hq
    have hn := (boost_bound hD (dx_nn S ha hv hq.1) hq.2.le).1
    exact mul_nonneg (exp_pos _).le (add_nonneg zero_le_one (mul_nonneg hb hn))
  have he : (fun q => (ENNReal.ofReal (K q)).toReal • H q) =ᵐ[dI a r]
      fun q => field a V f g (tilt b D) q * H q := by
    filter_upwards [hp] with q hq
    rw [ENNReal.toReal_ofReal hq,smul_eq_mul]
  rw [dIH,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hf,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hf,
    integral_congr_ae he]
  refine ⟨(hi.smul_measure ENNReal.ofReal_ne_top).congr he.symm,?_⟩
  rw [dI,integral_smul_measure,ENNReal.toReal_ofReal hr,smul_eq_mul]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.under_tilt

