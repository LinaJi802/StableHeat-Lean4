import checks.RankedValues

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

lemma coins_ok (a) : ∀ᵐ o ∂sample a, ∀ n, o.2 n ∈ Ioo (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae in_range

variable (hs : Setup a d μ B K H U)
include hs

lemma now_nn (i k I) :
    0 ≤ᵐ[sample a] valued a U.j i k I (massNow U a d μ) := by
  apply valued_nn
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j] with o ho he
  exact (ho i he.1 _).nn

lemma end_nn (i k I) :
    0 ≤ᵐ[sample a] valued a U.j i k I (lastMass U a d μ) := by
  apply valued_nn
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j] with o ho he
  exact (ho i he.1 _).nn

lemma tested_nn (i k l I) :
    0 ≤ᵐ[sample a] valued a U.j i k I (testedPair U a d μ H l) := by
  apply valued_nn
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j] with o ho he
  unfold testedPair
  rw [Set.indicator]
  split
  · exact mul_nonneg ((H.hl _ (grid_pos l) _).mass (ho i he.1 _)).1
      ((H.hl _ (grid_pos l) _).mass (ho k he.2.1 _)).1
  exact le_rfl

lemma capital_nn (i k) (hi : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    0 ≤ᵐ[sample a] valued a U.j i k I (pairCapital U a d μ) := by
  apply valued_nn
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j,coins_ok a] with o ho hc he
  exact mul_nonneg (ho i he.1 _).nn
    (hs.toConditions.gain_pos hc (hi _ _ _ he.2.2.2).2).le

lemma capital_le (i k) (hi : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    valued a U.j i k I (pairCapital U a d μ) ≤ᵐ[sample a] fun o =>
      (major a (relax U.H) * Selection.weight a U.j) *
        valued a U.j i k I (massNow U a d μ) o := by
  filter_upwards [order_at_ranks hs.ha hs.hd.1 μ U.j,coins_ok a] with o ho hc
  by_cases he : o ∈ positions a U.j i k I
  · rw [valued,valued,indicator_of_mem he,indicator_of_mem he,readPair,pairCapital,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hs.toConditions.gain hc (hi _ _ _ he.2.2.2).2).2.2 (ho i he.1 _).nn
  rw [valued,valued,indicator_of_notMem he,indicator_of_notMem he,mul_zero]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.now_nn
#print axioms StableHeat.Cut.Ranked.end_nn
#print axioms StableHeat.Cut.Ranked.tested_nn
#print axioms StableHeat.Cut.Ranked.capital_nn
#print axioms StableHeat.Cut.Ranked.capital_le

