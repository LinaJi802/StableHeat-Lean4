import checks.Localization

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Shooting

/-- Formula (3.11) including the supremum in space and the bound for
the rescaled potential. Constants are uniform over the background. -/
theorem response_sup {a b : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) :
    ∃ C ≥ 1, ∃ D > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
      Gaussian b L f → Data g → ∀ t > 0,
      let m := pulse a ε
      let j := test a h f
      let R := fun x => Y a m j t x - Y a m zero t x
      (∀ x, backgroundIncrement a m g j t x ∈ Icc 0 (R x)) ∧
      (⨆ x, |R x|) ≤ h^(-p a) * (C*L) * min 1 ((t/h)^(-(Lambda a+1/2))) ∧
      (∀ z, Wg a ε (fun y => g y + j y) t z - Wg a ε g t z ∈
        Icc 0 (D*L^(a-1)*min (t/h) ((t/h)^(-((a-1)*ρ a (Lambda a))))) ) := by
  obtain ⟨C,hC,hr⟩ := response_bound ha hb
  obtain ⟨D,hD,hw⟩ := potential_localization ha hb
  refine ⟨C,hC,D,hD,?_⟩
  intro ε h L f g he hh hL hf hg t ht
  have h₁ := hr he hh hL hf hg t ht
  refine ⟨fun x => ⟨(h₁ x).1,(h₁ x).2.1⟩,ciSup_le fun x => ?_,hw he hh hL hf hg t ht⟩
  exact (abs_of_nonneg ((h₁ x).1.trans (h₁ x).2.1)).trans_le (h₁ x).2.2

end StableHeat.Mix

#print axioms StableHeat.Mix.response_sup

