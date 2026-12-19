import checks.ObservationWindows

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


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}

variable [IsProbabilityMeasure Q]
variable (hD : Signal Q ℱ T D O R B)
include hD

lemma Signal.displacement :
    ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, |accumulated 0 R (w,r)| ≤ B*r := by
  filter_upwards [hD.paths] with w hw r hr
  have hs : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hr.2
  exact abs_integral_le_integral_abs.trans (bound_primitive hr.1 (hw.1.mono_set hs)
    (ae_restrict_of_ae_restrict_of_subset hs hw.2))

lemma Signal.continuous_part :
    Multiplier Q ℱ 0 T (baselinePath D R) R := by
  have h₀ := hD.read 0 ⟨le_rfl,hD.time⟩
  refine ⟨((h₀.mono (ℱ.le _) le_rfl).comp measurable_fst).add
    (accumulated_meas hD.cost.meas 0),
    fun r hr => (h₀.mono (ℱ.mono hr.1) le_rfl).add (hD.cost.integral 0 r),
    fun r _ => hD.cost.read r,⟨1+B*T,add_nonneg zero_le_one (mul_nonneg hD.positive hD.time),?_⟩,
    ⟨B*T,hD.cost.meas,?_⟩,?_⟩
  · filter_upwards [hD.displacement] with w hw r hr
    have hh := hD.unit 0 ⟨le_rfl,hD.time⟩ w
    exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hh.1).trans_le hh.2)
      ((hw r hr).trans (mul_le_mul_of_nonneg_left hr.2 hD.positive)))
  · exact hD.paths.mono fun _ h => ⟨h.1,bound_primitive hD.time h.1 h.2⟩
  filter_upwards [hD.paths] with w hw
  have h := Scalar.primitive hw.1 hD.time
  refine ⟨(Scalar.const (D 0 w) 0 T).ac.add h.ac,?_⟩
  filter_upwards [h.diff] with r hr
  exact hr.const_add (D 0 w)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Signal.displacement
#print axioms StableHeat.Growth.Dyadic.Signal.continuous_part

