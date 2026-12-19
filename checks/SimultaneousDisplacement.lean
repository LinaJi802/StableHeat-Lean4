import checks.SecondMomentByRank
import checks.BadEventMass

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

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma displacement_eq (H : Target) :
    displacement H = H.z * (2:ℝ)^(-H.β)/4 := by
  rw [displacement,Target.floor,one_div,inv_rpow zero_le_two,rpow_neg zero_le_two]

variable (hs : Setup a d μ B K H U)
include hs

/-- One full-measure set for every rank. The time interval stays [1,3]. -/
theorem displacement_all (hj : 2 ≤ U.j) :
    ∀ᵐ o ∂sample a, ∀ i, rankHit U a d μ B K H i o →
      H.z * (2:ℝ)^(-H.β)/4 ≤ |Area.cutoff a μ d (turn a U.j i o.1) - Area.cutoff a μ d o.1| := by
  rw [← displacement_eq H]
  exact ae_all_iff.mpr (rank_displaced hs.ha hs.hd.1 hj μ B K H)

lemma force_deviation {F : World → ℝ} (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r)
    (hf : Concentration.known r F) (i) :
    ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ deviation a μ d H F ∨ (Randomized.T a U.j i z).1 ∈ deviation a μ d H F := by
  filter_upwards [displacement_all hs hj,
    Measure.quasiMeasurePreserving_fst.ae (invisible hs.ha hr i)] with z hz hv he
  rcases Concentration.triangle (z := F z.1) ((displacement_eq H).trans_le (hz i he)) with hy|hy
  · exact Or.inl hy
  rw [← hf hv] at hy
  exact Or.inr hy

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.displacement_eq
#print axioms StableHeat.Cut.Ranked.displacement_all
#print axioms StableHeat.Cut.Ranked.force_deviation

