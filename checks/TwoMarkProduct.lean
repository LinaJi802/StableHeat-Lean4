import checks.MassAtSecondRank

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

def relativeDeficit (U : Rule) (a d : ℝ) (μ : State) (p q : Mark) (l : ℕ)
    (t : ℝ) (w : World) :=
  max (deficit (lens (grid l) p.2.1) (branches a d μ U.j w p (q.1-p.1+t)))
    (deficit (lens (grid l) q.2.1) (branches a d μ U.j w q t))

def markedExit (U : Rule) (a d : ℝ) (μ : State) (p q : Mark) (l : ℕ) :=
  alarm (relativeDeficit U a d μ p q l)

def testedPair (U : Rule) (a d : ℝ) (μ : State) (H : Target) (l : ℕ)
    (o : Outcome) (p q : Mark) :=
  (running (markedExit U a d μ p q l) (H.pause l)).indicator
    (fun w => localTest (lens (grid l) p.2.1) (branches a d μ U.j w p (q.1-p.1+H.pause l)) *
      localTest (lens (grid l) q.2.1) (branches a d μ U.j w q (H.pause l))) o.1

lemma deficit_meas (U a d μ l t) (hw : Measurable W) (hp : Measurable P) (hq : Measurable Q) :
    Measurable (fun z => relativeDeficit U a d μ (P z) (Q z) l t (W z)) := by
  have he := mcurve a d μ U.j (mwipe hp.fst hw) hp
    ((hq.fst.sub hp.fst).add_const t)
  have he' := mcurve a d μ U.j (mwipe hq.fst hw) hq (measurable_const (a := t))
  exact ((mnet he).sub (measurable_const.mul (mlocalTest _ he hp.snd.fst))).max
    ((mnet he').sub (measurable_const.mul (mlocalTest _ he' hq.snd.fst)))

lemma exit_read (U a d μ l t) (hw : Measurable W) (hp : Measurable P) (hq : Measurable Q) :
    MeasurableSet {z | W z ∈ running (markedExit U a d μ (P z) (Q z) l) t} :=
  alarm_read (W := W) (V := fun z => relativeDeficit U a d μ (P z) (Q z) l) t
    (fun _ => deficit_meas _ _ _ _ _ _ hw hp hq)

lemma tested_meas (U a d μ H l) : BorelValue (testedPair U a d μ H l) := by
  let Z := Outcome × Mark × Mark
  have hw : Measurable (fun z : Z => z.1.1) := measurable_fst.fst
  have hp : Measurable (fun z : Z => z.2.1) := measurable_snd.fst
  have hq : Measurable (fun z : Z => z.2.2) := measurable_snd.snd
  have he := mcurve a d μ U.j (mwipe hp.fst hw) hp
    ((hq.fst.sub hp.fst).add_const (H.pause l))
  have he' := mcurve a d μ U.j (mwipe hq.fst hw) hq (measurable_const (a := H.pause l))
  have hr := ((mlocalTest (grid l) he hp.snd.fst).mul
    (mlocalTest (grid l) he' hq.snd.fst)).indicator (exit_read U a d μ l (H.pause l) hw hp hq)
  unfold BorelValue
  convert hr using 1
  funext z
  simp only [testedPair,Set.indicator,mem_ofPred_eq,Pi.mul_apply,Pi.sub_apply,branches]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.deficit_meas
#print axioms StableHeat.Cut.Ranked.exit_read
#print axioms StableHeat.Cut.Ranked.tested_meas

