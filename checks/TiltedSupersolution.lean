import checks.ExpandingInitialData

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

variable {Q u : SpaceTime} {b : ℝ}

lemma scale_within (hu : Within Q u) (hc : 0 ≤ c) :
    Within (fun t x => c * Q t x) (fun t x => c * u t x) :=
  ⟨measurable_const.mul hu.meas,fun _ ht _ => mul_nonneg hc (hu.nn _ ht _),
    fun _ ht _ => mul_le_mul_of_nonneg_left (hu.le _ ht _) hc⟩

lemma tilt_super (ha : a ∈ Ioo (1:ℝ) 2) (hc : 1 ≤ c) (hu : 0 ≤ x) (b t) :
    E b t * (k b t * (c*x) - (c*x)^a) ≤ c * (E b t * (k b t * x - x^a)) := by
  have hp := zero_le_one.trans hc
  have hq : c ≤ c^a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc ha.1.le
  rw [Real.mul_rpow hp hu,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (E_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hu a)]

theorem scaled_tilt_integral (hQ : Free Q) (hc : 1 ≤ c) (hu : Within Q u)
    (H : Cap a (fun t x => c * Q t x) b) (ht : 0 < t) (x : ℝ) :
    J (tilted a b (fun r y => c * u r y)) t x ≤ c * J (tilted a b u) t x := by
  have H₀ := H.mono hQ (fun _ hr _ => le_mul_of_one_le_left (hQ.nonneg _ hr _) hc)
  have h₀ := H₀.tilted_bound hu
  have h₁ := H.tilted_bound (scale_within hu (zero_le_one.trans hc))
  have hi := Ek_rate H.pos
  unfold J
  rw [← integral_const_mul]
  apply integral_mono_ae (h₁.back_integrable H.free hi ht x)
    ((h₀.back_integrable hQ hi ht x).const_mul c)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [back]
  rw [← P_scale]
  exact P_mono (h₁.bb H.free hr.1) ((h₀.bb hQ hr.1).scale c)
    (fun y => tilt_super H.expnt hc (hu.nn _ hr.1 y) _ _) _ _

end Details

end Manuscript

#print axioms Manuscript.Details.scale_within
#print axioms Manuscript.Details.tilt_super
#print axioms Manuscript.Details.scaled_tilt_integral

