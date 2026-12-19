import checks.PerturbedValues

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

variable (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero)
include H hF

variable (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hT : T ≤ 1)
  (hA : MeasurableSet[ℱ s] A)
include hs hst ht hT hA

theorem trial_equation (hk : 0 < k) :
    Increment (P.restrict A) s t (trialFlux a k T F u v)
      ((∫ w in A, changeAt X Y k T F t w ∂P) -
        ∫ w in A, changeAt X Y k T F s w ∂P) := by
  have hl := H.low.shrink (ht.trans hT)
  have hh := H.high.shrink (ht.trans hT)
  have h₁ := Dynkin.mild_on hA hl hl H.ha (shift_flow hk.le) hF hs hst ht
  have h₂ := Dynkin.mild_on hA hh hl H.ha (shift_flow hk.le) hF hs hst ht
  have h₃ := Dynkin.Increment.sub h₁ h₂
  let U := fun p : Ω × ℝ => inclined a k (F (T-p.2)) (v p.2 p.1) (v p.2 p.1) -
    inclined a k (F (T-p.2)) (u p.2 p.1) (v p.2 p.1)
  have h₄ : Integrable U (clock (P.restrict A) s t) := h₃.int
  refine ⟨h₄.div_const k,?_⟩
  have splitAt (r) (hr : r ∈ Icc (0:ℝ) 1) :
      (∫ w in A, changeAt X Y k T F r w ∂P) =
        ((∫ w in A, trial Y Y k T F r w ∂P) - ∫ w in A, trial X Y k T F r w ∂P)/k := by
    obtain ⟨hi,hj⟩ := trial_pair (H := H) (T := T) hF hk.le hr
    rw [show changeAt X Y k T F r = fun w => (trial Y Y k T F r w - trial X Y k T F r w)/k
      from rfl,integral_div,integral_sub hi.integrableOn hj.integrableOn]
  change (∫ p, U p / k ∂clock (P.restrict A) s t) = _
  rw [integral_div,splitAt _ ⟨hs.trans hst,ht.trans hT⟩,splitAt _ ⟨hs,hst.trans (ht.trans hT)⟩,
    ← sub_div,sub_sub_sub_comm]
  exact congrArg (fun x => x/k) h₃.value

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.trial_equation

