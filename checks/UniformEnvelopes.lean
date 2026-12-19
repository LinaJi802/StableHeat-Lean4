import checks.AcceptedPrefixes

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η B K β z b : ℝ} {μ : State} {U : Rule}
    {ω : World} {u : Coins} {q : Mark}

/-- The same constants and rules give the packing, actual post-insertion
prefix estimates (4.18), and the all-time tilted envelope (4.20). -/
theorem uniform_envelope (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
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
  filter_upwards [growth ha hl hμ hB hb hβ] with η hh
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

#print axioms StableHeat.Selection.Randomized.uniform_envelope

