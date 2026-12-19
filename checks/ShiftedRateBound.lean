import checks.MeasurableDrift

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


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

local notation "r₀" => driftRate a T F u v
local notation "D₀" => reading Y T F
local notation "g₀" => flux a T F u v

omit [IsProbabilityMeasure P] in
lemma flux_as_rate (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero)
    (hs : 0 ≤ s) (ht : t ≤ 1) (T) :
    ∀ᵐ q ∂clock P s t, flux a T F u v q = Mₜ q.2 q.1 * driftRate a T F u v q := by
  obtain ⟨C,_,hb⟩ := hF.base.bound
  filter_upwards [H.scene hs ht,(H.high.shrink ht).slices hs,(H.low.shrink ht).slices hs]
    with q hq hu hv
  have he : total (u q.2 q.1)-total (v q.2 q.1) = Mₜ q.2 q.1 := by
    rw [hu.total,hv.total]
    rfl
  rw [← he]
  exact drift_factor hq H.ha.1 ⟨hF.base.bb _,hF.nn _⟩ (fun y => (le_abs_self _).trans (hb _ y))

omit [IsProbabilityMeasure P] in
lemma drift_on_clock (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero) (hs : 0 ≤ s) (ht : t ≤ 1)
    (hb : ∀ r ∈ Icc s t, ∀ x, F (T-r) x ≤ C) :
    ∀ᵐ q ∂clock Q₀ s t, |r₀ q| ≤ C^(a-1) := by
  have ha : Q₀ ≪ P := withDensity_absolutelyContinuous _ _
  have hi : clock Q₀ s t ≪ clock P s t := ha.prod Measure.AbsolutelyContinuous.rfl
  apply hi.ae_le
  filter_upwards [H.scene hs ht,clock_time P s t] with q hq hr
  exact drift_bound hq H.ha.1 ⟨hF.base.bb _,hF.nn _⟩ (hb _ (Ioc_subset_Icc_self hr))

include W in
lemma drift_int (hF : Flow F Ito.zero) (hs : 0 ≤ s) (ht : t ≤ 1) :
    Integrable r₀ (clock Q₀ s t) := by
  let _ := W.prob
  obtain ⟨C,_,hc⟩ := hF.base.bound
  refine .of_bound (drift_pred H hF T).meas.aestronglyMeasurable (C^(a-1)) ?_
  simpa only [Real.norm_eq_abs] using
    (drift_on_clock (m₀ := m₀) H (T := T) hF hs ht (fun _ _ _ => (le_abs_self _).trans (hc _ _)))

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.flux_as_rate
#print axioms StableHeat.Growth.Dyadic.drift_on_clock
#print axioms StableHeat.Growth.Dyadic.drift_int

