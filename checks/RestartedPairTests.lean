import checks.TwoMarkProduct

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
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

lemma alarm_congr {F G : ℝ → World → ℝ} (he : ∀ t ≥ 0, F t w = G t ω) :
    alarm F w = alarm G ω := by
  unfold alarm
  congr 1
  ext r
  simp only [alarmSet,mem_ofPred_eq]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [he _ h]

variable (h : TwoPaths a d μ U.j ω p q) (hj : 1 ≤ U.j) (ht : q.1-p.1 < H.pause l)
include h hj ht

lemma exit_insert :
    markedExit U a d μ p q l (mark a (mark a ω p) q) =
    pairExit a d (stopped a d μ U.j p q ω) (laterSeed a d μ U.j ω p q)
      (lens (grid l) p.2.1) (lens (grid l) q.2.1) (future a q.1 ω) := by
  have hh : q.1-p.1 ≤ horizon U.j := by linarith only [ht,(H.duration l).2,horizon_long hj]
  refine alarm_congr ?_
  intro t ht'
  simp only [relativeDeficit,branches,h.early,h.late,h.runP hh t ht',h.runQ t ht',worse]

lemma tested_insert (c : Coins) :
    testedPair U a d μ H l (mark a (mark a ω p) q,c) p q =
    shortValue H a d p.2.1 q.2.1 l (stopped a d μ U.j p q ω)
      (laterSeed a d μ U.j ω p q) (future a q.1 ω) := by
  have hh : q.1-p.1 ≤ horizon U.j := by linarith only [ht,(H.duration l).2,horizon_long hj]
  have hp := (H.duration l).1.le
  let F := running (markedExit U a d μ p q l) (H.pause l)
  let G := running (pairExit a d (stopped a d μ U.j p q ω) (laterSeed a d μ U.j ω p q)
    (lens (grid l) p.2.1) (lens (grid l) q.2.1)) (H.pause l)
  have he : mark a (mark a ω p) q ∈ F ↔ future a q.1 ω ∈ G := by
    simp only [F,G,running,mem_ofPred_eq,exit_insert h hj ht]
  unfold testedPair shortValue survivalValue
  by_cases he' : mark a (mark a ω p) q ∈ F
  · rw [indicator_of_mem he',indicator_of_mem (he.mp he')]
    simp only [branches,h.early,h.late,h.runP hh _ hp,h.runQ _ hp]
    rfl
  rw [indicator_of_notMem he',indicator_of_notMem (mt he.mpr he')]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.alarm_congr
#print axioms StableHeat.Cut.Ranked.exit_insert
#print axioms StableHeat.Cut.Ranked.tested_insert

