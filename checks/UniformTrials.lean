import checks.SuccessMoments
import StableHeat.Randomized.Growth

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

/-- The same parameters, including the mass ceiling, work for all dyadic
scales. Only the rule and the small cutoff d vary. -/
def Trials (a : ℝ) (μ : State) (B K C : ℝ) (H : Target) (D : Mix.Bounds) :=
  ∀ j, 2 ≤ j → ∃ U : Rule, U.j = j ∧ U.H = D ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Setup a d μ B K H U ∧
      C ≤ ∫ v, value U a d μ B K v ∂sample a

theorem trials (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ B > 1, ∃ K > 0, ∃ C > 0, ∃ H D, Trials a μ B K C H D := by
  obtain ⟨B,β,δ,hB,hB',hβ,hβ',_,_⟩ := (packing_iff _ _).mpr hl
  have hp := zero_lt_one.trans (one_lt_p ha)
  obtain ⟨η,hη⟩ := (Randomized.growth ha hl hμ hB hB' hβ).exists
  obtain ⟨L,K,hK,C,hC,b,_,z,hz,D,_,hs⟩ := hη.exists
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := choose ha.1 (hp.trans hβ) (B := B) (by linarith only [hβ']) hz
    (major a (relax D))
  refine ⟨B,by linarith only [one_lt_p ha,hB],K,hK,C,hC,H,D,fun j hj => ?_⟩
  obtain ⟨U,hU,_,_,hj',hd⟩ := hs j
  refine ⟨U,hj',hU,?_⟩
  filter_upwards [hd] with d h
  refine ⟨⟨h.1,by omega,?_,by rwa [hU],h₃⟩,h.2.2.2.1⟩
  rw [h₁,h₂]
  exact h.2.2.2.2.2

/-- Existence form of (4.21)–(4.24) with all auxiliary parameters chosen
from the three hypotheses of the supercritical case. -/
theorem uniform_trials (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ B > 1, ∃ K > 0, ∃ H : Target, ∃ c₁ > 0, ∃ c₂ > 0, ∀ j ≥ 2,
      ∃ U : Rule, U.j = j ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), Setup a d μ B K H U ∧
        ENNReal.ofReal c₁ ≤ (∫⁻ z, countS U a d μ B K H z ∂sample a) ∧
        (∫⁻ z, countS U a d μ B K H z ^ 2 ∂sample a) ≤ ENNReal.ofReal c₂ := by
  obtain ⟨B,hB,K,hK,C,hC,H,D,hs⟩ := trials ha hl hμ
  refine ⟨B,hB,K,hK,H,lowRate H*C,mul_pos (lowRate_pos H) hC,
    secondRate a B K H D,secondRate_pos _ _ hK ..,fun j hj => ?_⟩
  obtain ⟨U,hj',hU,hd⟩ := hs j hj
  refine ⟨U,hj',?_⟩
  filter_upwards [hd] with d h
  have hi := uniform_moments h.1 h.2
  exact ⟨h.1,hi.1,by rw [← hU]; exact hi.2.2⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.trials
#print axioms StableHeat.Cut.Concentration.uniform_trials

