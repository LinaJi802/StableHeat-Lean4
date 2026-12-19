import checks.RankEventsKnown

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

def approvals (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (o : Outcome) (p q : Mark) :=
  accepted U a d μ B K o.1 o.2 p ∧ accepted U a d μ B K o.1 o.2 q

def inClass (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (l : ℕ)
    (o : Outcome) (p q : Mark) :=
  shellAt l p q ∧ approvals U a d μ B K o p q

def closeClass (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (l : ℕ)
    (o : Outcome) (p q : Mark) :=
  q.1-p.1 < H.pause l ∧ inClass U a d μ B K l o p q

lemma approvals_early (U a d μ B K) : Early a (approvals U a d μ B K) := by
  refine ⟨(maccepted _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd.fst).inter
    (maccepted _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd.snd),?_⟩
  intro o p q r hp hq
  exact and_congr (accepted_before _ _ _ _ _ _ _ _ (hp.trans hq).le)
    (accepted_before _ _ _ _ _ _ _ _ hq.le)

lemma class_early (U a d μ B K l) : Early a (inClass U a d μ B K l) :=
  ⟨(shell_meas l measurable_snd.fst measurable_snd.snd).inter
    (approvals_early U a d μ B K).borel,fun o p q r hp hq => and_congr_right fun _ =>
      (approvals_early U a d μ B K).fixed o p q r hp hq⟩

lemma close_early (U a d μ B K H l) : Early a (closeClass U a d μ B K H l) :=
  ⟨(measurableSet_lt (measurable_snd.snd.fst.sub measurable_snd.fst.fst) measurable_const).inter
    (class_early U a d μ B K l).borel,fun o p q r hp hq => and_congr_right fun _ =>
      (class_early U a d μ B K l).fixed o p q r hp hq⟩

def pairEvent (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i k l : ℕ) :=
  positions a U.j i k (inClass U a d μ B K l)

def shortEvent (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k l : ℕ) :=
  positions a U.j i k (closeClass U a d μ B K H l)

theorem class_known (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B K i k l) :
    MeasurableSet[information a U.j k]
      (forget (sample a) ⁻¹' pairEvent U a d μ B K i k l) :=
  positions_known ha (class_early ..) _ _ _

theorem short_known (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B K H i k l) :
    MeasurableSet[information a U.j k]
      (forget (sample a) ⁻¹' shortEvent U a d μ B K H i k l) :=
  positions_known ha (close_early ..) _ _ _

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.class_early
#print axioms StableHeat.Cut.Ranked.close_early
#print axioms StableHeat.Cut.Ranked.class_known
#print axioms StableHeat.Cut.Ranked.short_known

