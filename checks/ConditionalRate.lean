import checks.ShiftedRateBound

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

include W
theorem rate_identity (hF : Flow F Ito.zero) (hs : 0 ≤ s) (hs' : s ≤ t) (ht : t ≤ T)
    (hT : T ≤ 1) (hA : MeasurableSet[ℱ s] A) :
    Increment ((Q₀).restrict A) s t r₀
      ((∫ w in A, D₀ t w ∂Q₀) - ∫ w in A, D₀ s w ∂Q₀) := by
  let _ := W.prob
  let U (q : Ω × ℝ) := Mₜ q.2 q.1 * r₀ q
  have ht' := ht.trans hT
  have hi := mass_formula (H := H) hF hs hs' ht hT hA
  have he : g₀ =ᵐ[clock (P.restrict A) s t] U :=
    ae_mono (Dynkin.clock_le Measure.restrict_le_self) (flux_as_rate H hF hs ht' T)
  have hQ := (drift_int (T := T) W hF hs ht').mono_measure
    (Dynkin.clock_le (Measure.restrict_le_self (s := A)))
  have hU := hi.int.congr he
  refine ⟨hQ,?_⟩
  have h₁ : (∫ q, r₀ q ∂clock ((Q₀).restrict A) s t) =
      (∫ q, U q ∂clock (P.restrict A) s t)/m₀ := by
    unfold clock
    rw [integral_prod_symm _ hQ,integral_prod_symm _ hU,← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact W.restrict ⟨hs.trans hr.1.le,hr.2.trans ht'⟩ ((drift_pred H hF T).read r)
      (ℱ.mono hr.1.le _ hA)
  rw [h₁,← integral_congr_ae he,hi.value,sub_div,
    W.restrict ⟨hs.trans hs',ht'⟩ (reading_meas H hF T (hs.trans hs')) (ℱ.mono hs' _ hA),
    W.restrict ⟨hs,hs'.trans ht'⟩ (reading_meas H hF T hs) hA]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.rate_identity

