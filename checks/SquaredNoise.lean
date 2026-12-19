import checks.NoiseLaw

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

def bracketRate (O R R₂ : Ω × ℝ → ℝ) (q : Ω × ℝ) :=
  R₂ q - 2 * O q * R q

omit [IsProbabilityMeasure Q] in
lemma diff_sq_int {V : Ω → ℝ} (hu : MemLp U 2 Q) (hv : MemLp V 2 Q) :
    (∫ w, (U w - V w)^2 ∂Q) =
    (∫ w, U w^2 ∂Q) + (∫ w, V w * V w ∂Q) -
    ((∫ w, V w * U w ∂Q) + ∫ w, V w * U w ∂Q) := by
  have hx : Integrable (fun w => V w * U w) Q := hv.integrable_mul hu
  have hvv : Integrable (fun w => V w * V w) Q := hv.integrable_mul hv
  have huu : Integrable (fun w => U w ^ 2) Q := hu.integrable_sq
  rw [← integral_add hx hx,← integral_add huu hvv,
    ← integral_sub (f := fun w => U w ^ 2 + V w * V w) (g := fun w => V w * U w + V w * U w) (huu.add hvv) (hx.add hx)]
  apply integral_congr_ae
  filter_upwards with w
  ring

variable (hD : Signal Q ℱ T D O R B)
include hD

lemma Signal.square_state (hr : r ∈ Icc 0 T) (A : Set Ω) :
    (∫ w in A, noisePart D R r w ^ 2 ∂Q) =
    (∫ w in A, D r w ^ 2 ∂Q) +
      (∫ w in A, sample (fun q => baselinePath D R q * baselinePath D R q) r w ∂Q) -
      ((∫ w in A, payout (baselinePath D R) D r w ∂Q) +
       ∫ w in A, payout (baselinePath D R) D r w ∂Q) :=
  diff_sq_int ((unit_lp ((hD.read r hr).mono (ℱ.le _) le_rfl)
    (Eventually.of_forall (hD.unit _ hr))).mono_measure Measure.restrict_le_self)
    ((curve_square hD.continuous_part hr).mono_measure Measure.restrict_le_self)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.diff_sq_int
#print axioms StableHeat.Growth.Dyadic.Signal.square_state

