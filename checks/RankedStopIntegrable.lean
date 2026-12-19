import checks.RankIntegrals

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

variable (hs : Setup a d μ B K H U)
include hs


theorem optional_bounds (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    LiftBound a U.j k (valued a U.j i k I (massNow U a d μ))
      (valued a U.j i k I (lastMass U a d μ)) 1 ∧
    LiftBound a U.j k (valued a U.j i k I (lastMass U a d μ))
      (valued a U.j i k I (massNow U a d μ)) 1 := by
  constructor <;> intro A hA <;>
    simp only [valued_real,ENNReal.ofReal_one,one_mul,optional_pair hs hi he hA i,le_refl]

theorem now_int (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    Integrable (valued a U.j i k I (massNow U a d μ)) (sample a) :=
  LiftBound.integrable (optional_bounds hs i k hi he).1
    (valued_meas _ _ _ _ hi.borel (massNow_read ..).borel) (now_nn hs i k I)
    (end_int hs i k hi he)

theorem capital_int (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    Integrable (valued a U.j i k I (pairCapital U a d μ)) (sample a) := by
  refine ((now_int hs i k hi he).const_mul (major a (relax U.H) * Selection.weight a U.j)).mono'
    (valued_meas _ _ _ _ hi.borel (pairCapital_read ..).borel).aestronglyMeasurable ?_
  filter_upwards [capital_nn hs i k he,capital_le hs i k he] with o ho hc
  rw [Real.norm_of_nonneg ho]
  exact hc

theorem at_stop (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    (law a)[liftValue a (valued a U.j i k I (massNow U a d μ)) | information a U.j k] =
      liftValue a (valued a U.j i k I (massNow U a d μ)) :=
  condExp_of_stronglyMeasurable (information_le a U.j k)
    (read_held hs.ha hi (massNow_read ..) _ _ _).stronglyMeasurable
    (lift_integrable (now_int hs i k hi he))

theorem capital_at_stop (i k : ℕ) (hi : Early a I)
    (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    (law a)[liftValue a (valued a U.j i k I (pairCapital U a d μ)) | information a U.j k] =
      liftValue a (valued a U.j i k I (pairCapital U a d μ)) :=
  condExp_of_stronglyMeasurable (information_le a U.j k)
    (read_held hs.ha hi (pairCapital_read ..) _ _ _).stronglyMeasurable
    (lift_integrable (capital_int hs i k hi he))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.optional_bounds
#print axioms StableHeat.Cut.Ranked.now_int
#print axioms StableHeat.Cut.Ranked.capital_int
#print axioms StableHeat.Cut.Ranked.at_stop
#print axioms StableHeat.Cut.Ranked.capital_at_stop

