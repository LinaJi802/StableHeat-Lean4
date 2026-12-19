import checks.SignalWave
import checks.BadScales

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


def spread (a L h ξ : ℝ) : Surface := fun r => Heat.P r (screenTest a L h ξ)

def profile (a h ξ T s : ℝ) (y : ℝ) :=
  h^(-p a) * Heat.P (T-s) (window (1/32) h ξ) y

lemma spread_profile (a L h ξ T s : ℝ) :
    spread a L h ξ (T-s) = fun y => L * profile a h ξ T s y := by
  funext y
  unfold spread screenTest
  rw [P_scale,profile,mul_assoc]

lemma screen_flow (hL : 0 < L) (hh : 0 < h) (a ξ) :
    Flow (spread a L h ξ) Ito.zero := by
  have hd := screenTest_data a hL hh ξ
  have hc : Continuous (screenTest a L h ξ) := continuous_const.mul (window_ct ..)
  refine ⟨⟨param_P (F := fun _ : ℝ × ℝ => screenTest a L h ξ) measurable_fst measurable_snd
    (hd.meas.comp measurable_snd), heat_continuous hd.toBB hc,
    P_time hd.toBB hc,?_⟩,Ito.zero_field,fun t => (hd.propagate t).nn,?_⟩
  · obtain ⟨C,hC⟩ := hd.bound
    exact ⟨C,(abs_nonneg _).trans (hC 0),P_bound hC⟩
  intro t _ y
  simp [spread,J,back,Ito.zero,Heat.P]

lemma spread_bound (hL : 0 < L) (hh : 0 < h) (a ξ r y) :
    spread a L h ξ r y ≤ L*h^(-p a) := by
  apply (le_abs_self _).trans (P_bound _ _ _)
  intro x
  rw [abs_of_nonneg ((screenTest_data a hL hh ξ).nn x)]
  exact mul_le_of_le_one_right (by positivity) (window_le (by norm_num) _ _ _)

lemma profile_bound (hh : 0 < h) (a ξ T s y) :
    profile a h ξ T s y ≤ h^(-p a) := by
  have he := spread_bound zero_lt_one hh a ξ (T-s) y
  simpa only [spread_profile,one_mul] using he

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.spread_profile
#print axioms StableHeat.Growth.Dyadic.screen_flow
#print axioms StableHeat.Growth.Dyadic.spread_bound
#print axioms StableHeat.Growth.Dyadic.profile_bound

