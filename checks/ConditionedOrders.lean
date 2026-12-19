import checks.ConditionedGrowth
import checks.UniformEnvelopes
import checks.AreaLimit

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η B K β z b : ℝ} {μ : State} {U : Rule}
    {ω : World} {u : Coins} {q : Mark}

theorem uniform_envelope_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hB : 2*p a < B) (hb : B < 3-2*ρ a (Lambda a)) (hβ : p a < β) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ),
      ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ z > 0, ∃ H : Bounds,
      Successful a μ B β η L K c b z H ∧
      ∀ j, ∃ U : Rule, U.H = H ∧ U.η = η ∧ U.L = L ∧ U.j = j ∧
        ∀ᶠ d in 𝓝[>] (0:ℝ), Conditions a d B K U ∧
          c ≤ (∫ v, value U a d μ B K v ∂sample a) ∧
          ∀ ω u, (∀ i, u i ∈ Ioo (0:ℝ) 1) → ∀ q, accepted U a d μ B K ω u q →
          let Y₀ := seed a d μ j (wipe q.1 ω) q
          let m₀ := U.massAt a d μ ω q
          let Q₀ := Cut.biased a d Y₀.1 Y₀.2 m₀
          m₀ ∈ Icc (lowerJump a (relax H)*grid j^p a) (major a (relax H)*grid j^p a) ∧
          (∀ k ≤ j, Statement.prefixMass a L q.2.1 Y₀.2 k ≤
            η*k + ((relax H).C₀ + 2*L*major a (relax H))) ∧
          Cut.Couple a d Y₀.1 Y₀.2 m₀ ∧ IsProbabilityMeasure Q₀ ∧
          4/5 ≤ Q₀.real {w | ∀ t ∈ Icc 0 (1-grid j),
            z*(grid j+t)^β ≤ Cut.excess a d Y₀.1 Y₀.2 t w} := by
  filter_upwards [growth_by_conditioning ha hl hμ hB hb hβ] with η hh
  filter_upwards [hh,self_mem_nhdsWithin] with L he hL
  obtain ⟨K,hK,c,hc,b,hb',z,hz,H,_,h⟩ := he
  refine ⟨K,hK,c,hc,b,hb',z,hz,H,h,fun j => ?_⟩
  obtain ⟨U,hU,hη,hL',hj,hu⟩ := h j
  refine ⟨U,hU,hη,hL',hj,?_⟩
  filter_upwards [hu] with d hd
  refine ⟨hd.1,hd.2.2.2.1,?_⟩
  intro ω u h₀ q hp
  have h₁ := accepted_prefixes hd.1 (hL'.symm ▸ (show 0 < L from hL).le) h₀ hp
  have h₂ := hd.2.2.2.2.2 ω u h₀ q hp
  rw [←hj,←hU,←hη,←hL']
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2.2.1,h₂.2.2.2.2⟩

end StableHeat.Selection.Randomized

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

theorem trials_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ B > 1, ∃ K > 0, ∃ C > 0, ∃ H D, Trials a μ B K C H D := by
  obtain ⟨B,β,δ,hB,hB',hβ,hβ',_,_⟩ := (packing_iff _ _).mpr hl
  have hp := zero_lt_one.trans (one_lt_p ha)
  obtain ⟨η,hη⟩ := (Randomized.growth_by_conditioning ha hl hμ hB hB' hβ).exists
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

end StableHeat.Cut.Concentration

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

theorem cutoff_gap_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, Area.Gap a μ ξ := by
  obtain ⟨B,_,K,hK,C,hC,H,D,hs⟩ := trials_by_conditioning ha hl hμ
  obtain ⟨ξ,hξ,h⟩ := hs.away ha hK hC
  have hv n : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) (grid n) := Ioo_mem_nhdsGT (grid_pos n)
  choose d hd he using fun n => ((hv n).and (h _ (grid_pos n))).exists
  refine ⟨ξ,hξ,d,grid,fun n => (hd n).1,grid_pos,?_,Mix.grid_lim,he⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Mix.grid_lim
    (fun n => (hd n).1.le) (fun n => (hd n).2.le)

end StableHeat.Cut.Concentration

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

open Joint Loeb Poisson

theorem gap_runs_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ (D E : ℕ → ℝ) (R : Run a μ D) (S : Run a μ E), ∃ ξ > 0,
      (∀ n, ξ < (base a).real (Area.apart a μ (D n) (E n) ξ)) ∧
      ξ ≤ (Q a).real {w | ξ ≤ |Area.area R.state w - Area.area S.state w|} := by
  obtain ⟨ξ,hξ,D,E,hD,hE,hD',hE',he⟩ := cutoff_gap_by_conditioning ha hl hμ
  exact ⟨D,E,Run.build ha μ hD hD',Run.build ha μ hE hE',ξ,hξ,he,closed_limit _ _ he⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Selection.Randomized.uniform_envelope_by_conditioning
#print axioms StableHeat.Cut.Concentration.trials_by_conditioning
#print axioms StableHeat.Cut.Concentration.cutoff_gap_by_conditioning
#print axioms StableHeat.Cut.Concentration.gap_runs_by_conditioning

