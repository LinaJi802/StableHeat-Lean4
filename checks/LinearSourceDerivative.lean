import checks.LinearSlope

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable {U V : SpaceTime}

lemma linear_derivative (ha : 1 < a) (hL : 0 < L) (hu : Field u) (hv : Field v)
    (hd : SpatialDerivative u U) (he : SpatialDerivative v V)
    (hp : ∀ t x, 0 < u t x) (hn : ∀ t x, 0 ≤ v t x)
    (hb : ∀ t x, L * v t x ≤ u t x) :
    SpatialDerivative (linearSource a u v) (linearSlope a u v U V) := by
  have hh := hu.power (sub_nonneg.mpr ha.le) (fun t x => (hp t x).le)
  have hr : Controlled (fun t x => v t x / u t x) := by
    refine ⟨hv.meas.div hu.meas,fun _ _ => ⟨L⁻¹,by positivity,fun t _ x => ?_⟩⟩
    rw [abs_of_nonneg (div_nonneg (hn t x) (hp t x).le),div_le_iff₀ (hp t x)]
    exact (le_inv_mul_iff₀ hL).mpr (hb t x)
  refine ⟨fun t x => linear_deriv hd he (hp t x) _,
    control_mul (control_mul (control_const _) (control hh)) (control_add
      (control_mul (control_mul (control_const _) hr) hd.bound) he.bound),fun x => ?_⟩
  exact (continuous_const.mul (hh.time x)).mul
    (((continuous_const.mul ((hv.time x).div (hu.time x) (fun t => (hp t x).ne'))).mul
      (hd.time x)).add (he.time x))

lemma Input.source_gradient (H : Input a L f) (hL : 0 < L) (hs : 0 < s) :
    ∃ G, SpatialDerivative (sourceAt s a L f) G := by
  obtain ⟨g,hg⟩ := H.smoothStart hL hs
  obtain ⟨U,hU⟩ := H.shift_gradient hs
  have hp (t : ℝ) := add_pos_of_nonneg_of_pos (le_max_right t 0) hs
  exact ⟨_,linear_derivative H.ha.1 hL (H.resetY_field hs) hg.field hU hg.dx
    (fun t => H.Y_pos hL (hp t)) (fun t x => (H.B_pos (hp t) x).le)
    (fun t => H.derivative_le hL (hp t))⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.linear_derivative
#print axioms StableHeat.Mix.Input.source_gradient

