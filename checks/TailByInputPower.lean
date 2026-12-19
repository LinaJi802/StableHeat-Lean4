import checks.InputOnGivenRain

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p
open Manuscript.Details (cutRoot cutJump cutRoot_pred cutJump_known regular_mass_integral)
open Counting (Rain)
open Poisson (inputPower peak IntegralOn Known)

variable [IsProbabilityMeasure P] (R : Rain a P ℱ) (H : Couple a d μ ν m)
include H

lemma cut_gap_maximal (ht : T ∈ Icc (0:ℝ) 1) (hv : 0 < v) :
    P.real {w | v < peak (centeredGap R d μ ν) T w} ≤ 4^a*v^(-a)*(T*m) := by
  have hb := cut_gap_power R H ht
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg ht.1 H.pos.le)] at hl
  exact (((gap_integral R H T).tail H.ha ht.1 (gap_predictable R d μ ν)
    (lt_of_le_of_lt hb ENNReal.ofReal_lt_top) (points_known R d μ ν)
    (point_bound R H T) hv).trans (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

omit [IsProbabilityMeasure P] in
lemma centered_gap_value (T : ℝ) (w : Ω) :
    centeredGap R d μ ν T w = excess a d μ ν T (R.config w) - m := by
  change (mass (state a d μ T (R.config w)) - mass μ) -
    (mass (state a d ν T (R.config w)) - mass ν) =
      (mass (state a d μ T (R.config w)) - mass (state a d ν T (R.config w))) - m
  rw [← H.init]
  ring

include R in
theorem rain_tail (ht : T ∈ Icc (0:ℝ) 1) (hu : 2*m ≤ u) :
    (base a).real {w | u < excess a d μ ν T w} ≤ 4^a*(u/2)^(-a)*(T*m) := by
  have hp : 0 < u := (mul_pos (by norm_num : (0:ℝ) < 2) H.pos).trans_le hu
  have he : MeasurableSet {w | u < excess a d μ ν T w} :=
    measurableSet_lt measurable_const (mexcess a d μ ν T)
  rw [measureReal_def,← R.config_law.measure_preimage he.nullMeasurableSet]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (cut_gap_maximal R H ht (half_pos hp))
  filter_upwards [(gap_integral R H T).cadlag] with w hw hv
  change u < excess a d μ ν T (R.config w) at hv
  refine (Poisson.peak_hit hw ht.1 _).mpr ⟨T,mem_insert _ _,ht.1,?_,mem_univ _⟩
  change u/2 < |centeredGap R d μ ν T w|
  exact lt_of_lt_of_le (by rw [centered_gap_value R H]; linarith only [hv,hu])
    (le_abs_self (centeredGap R d μ ν T w))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.cut_gap_maximal
#print axioms StableHeat.Cut.Concentration.centered_gap_value
#print axioms StableHeat.Cut.Concentration.rain_tail

