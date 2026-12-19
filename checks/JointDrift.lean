import checks.ClockPerturbation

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

theorem mass_formula :
    Increment (P.restrict A) s t (flux a T F u v)
      ((∫ w in A, Mₜ t w * reading Y T F t w ∂P) -
        ∫ w in A, Mₜ s w * reading Y T F s w ∂P) := by
  let ν := clock (P.restrict A) s t
  have hle : ν ≤ clock P s t := Dynkin.clock_le Measure.restrict_le_self
  have hg : Tendsto grid atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Mix.grid_lim,Eventually.of_forall grid_pos⟩
  have hsce := ae_mono hle (H.scene hs (ht.trans hT))
  have h₀ (n) := trial_equation (H := H) hF hs hst ht hT hA (grid_pos n)
  have hm (n) := (h₀ n).int.aestronglyMeasurable
  obtain ⟨C,_,hC⟩ := hF.base.bound
  have hV (r) : Data (F r) := ⟨hF.base.bb _,hF.nn _⟩
  have hb (r y) := (le_abs_self _).trans (hC r y)
  have hlim : ∀ᵐ q ∂ν, Tendsto (fun n => trialFlux a (grid n) T F u v q)
      atTop (𝓝 (flux a T F u v q)) := by
    filter_upwards [hsce] with q hq
    exact (netSlope_limit hq H.ha.1 (hV _) (hb _)).comp hg
  let B (q) := chargeConst a C * totals u v q
  have hdom (n : ℕ) : ∀ᵐ q ∂ν, ‖trialFlux a (grid n) T F u v q‖ ≤ B q := by
    filter_upwards [hsce] with q hq
    rw [Real.norm_eq_abs]
    exact netSlope_bound hq H.ha.1 (hV _) (hb _) (Mix.grid_mem n)
  have hj : Integrable B ν :=
    ((totals_int_segment (H.high.shrink (ht.trans hT)) (H.low.shrink (ht.trans hT)) hs).mono_measure
      hle).const_mul _
  refine ⟨hj.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_,?_⟩
  · filter_upwards [hlim,ae_all_iff.mpr hdom] with q hq hd
    exact le_of_tendsto hq.norm (Eventually.of_forall hd)
  have h₁ := tendsto_integral_of_dominated_convergence B hm hj hdom hlim
  have h₂ := ((change_limit (H := H) hF ⟨hs.trans hst,ht.trans hT⟩ A T).sub
    (change_limit (H := H) hF ⟨hs,hst.trans (ht.trans hT)⟩ A T)).comp hg
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => (h₀ n).value.symm))

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.mass_formula

