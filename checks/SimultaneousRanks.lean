import checks.ShortConditionalRanks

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

def rate (H : Target) (a : ℝ) (U : Rule) (l : ℕ) :=
  pairRate H a (relax U.H) * (Selection.weight a U.j * (grid l)^(-H.power))

lemma rate_pos (H a U l) : 0 < rate H a U l :=
  mul_pos (pairRate_pos ..) (mul_pos (Selection.weight_pos ..) (rpow_pos_of_pos (grid_pos l) _))

lemma fee_real (H a U l) : Concentration.fee H a U (grid l) = ENNReal.ofReal (rate H a U l) :=
  (ENNReal.ofReal_mul (pairRate_pos ..).le).symm

variable (hs : Setup a d μ B K H U)
include hs

lemma simultaneous_bound (i k l : ℕ) :
    LiftBound a U.j k
      (unitEvent (pairEvent U a d μ B K i k l ∩ joined U a d μ B K H i k))
      (valued a U.j i k (inClass U a d μ B K l) (massNow U a d μ)) (rate H a U l) := by
  refine real_success (I := inClass U a d μ B K l) ?_ i k
  rw [← fee_real]
  exact pair_bound hs l

/-- Joint success conditioned at the time of the second rank, on the actual
event of two accepted ranks in the prescribed distance class. -/
theorem simultaneous (i k l : ℕ) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] o ≤
        rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o := by
  have h := class_early U a d μ B K l
  have he : ∀ o p q, inClass U a d μ B K l o p q → approvals U a d μ B K o p q :=
    fun _ _ _ h => h.2
  have hm := valued_meas a U.j i k h.borel (massNow_read U a d μ).borel
  have hb := condition_success (simultaneous_bound hs i k l)
    (rate_pos ..).le (class_meas ..) (joined_meas _ _ _ _ _ _ _ _ hs.hj)
    (class_known hs.ha ..) hm (now_nn hs i k _) (now_int hs i k h he)
  rw [at_stop hs i k h he] at hb
  filter_upwards [hb] with o ho hd
  have hc := ho hd
  dsimp only [liftValue,valued] at hc
  unfold pairEvent at hd
  rw [indicator_of_mem hd] at hc
  exact hc

theorem all_simultaneous :
    ∀ᵐ o ∂law a, ∀ i k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
      (law a)[liftValue a (unitEvent (joined U a d μ B K H i k)) | information a U.j k] o ≤
        rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => simultaneous hs i k l

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.rate_pos
#print axioms StableHeat.Cut.Ranked.fee_real
#print axioms StableHeat.Cut.Ranked.simultaneous_bound
#print axioms StableHeat.Cut.Ranked.simultaneous
#print axioms StableHeat.Cut.Ranked.all_simultaneous

