import checks.TestJointExit
import checks.OrderedPairs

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

/-- The full selection sequence is known at time zero. Sections at
every fixed sequence of coins are events in the canonical noise past. -/
@[instance_reducible] def known (a t : ℝ) : MeasurableSpace Outcome where
  MeasurableSet' E := MeasurableSet E ∧ ∀ c : Coins, MeasurableSet[flow a t] {w | (w,c) ∈ E}
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ => @MeasurableSet.empty World (flow a t)⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun c => (h.2 c).compl⟩
  measurableSet_iUnion := by
    intro E h
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun c => ?_⟩
    simp only [mem_iUnion,ofPred_exists]
    exact MeasurableSet.iUnion fun i => (h i).2 c

def histories (a : ℝ) : Filtration ℝ (inferInstance : MeasurableSpace Outcome) where
  seq := known a
  mono' _ _ h _ he := ⟨he.1,fun c => (flow a).mono h _ (he.2 c)⟩
  le' _ _ h := h.1

instance histories_right (a) : (histories a).IsRightContinuous := by
  constructor
  intro t E hE
  rw [Filtration.rightCont_eq] at hE
  have h (r) (hr : t < r) : MeasurableSet[histories a r] E :=
    MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp hE r) hr
  refine ⟨(h (t+1) (lt_add_one t)).1,fun c => ?_⟩
  refine ⟨((h (t+1) (lt_add_one t)).2 c).1,fun w p hp => ?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hp
  exact ((h r hr).2 c).2 w p hr'

lemma read_coins (a t) : Measurable[histories a t] (Prod.snd : Outcome → Coins) := by
  intro E hE
  exact ⟨measurable_snd hE,fun c => ⟨measurable_prodMk_right (measurable_snd hE),
    fun _ _ _ => Iff.rfl⟩⟩

lemma read_noise (a t) : Measurable[histories a t,flow a t] (Prod.fst : Outcome → World) :=
  fun _ hE => ⟨measurable_fst ((flow a).le _ _ hE),fun _ => hE⟩

lemma read_event (hm : MeasurableSet A)
    (hl : ∀ c w p, t < p.1 → ((mark a w p,c) ∈ A ↔ (w,c) ∈ A)) :
    MeasurableSet[histories a t] A :=
  ⟨hm,fun c => ⟨measurable_prodMk_right hm,hl c⟩⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.histories_right
#print axioms StableHeat.Cut.Ranked.read_coins
#print axioms StableHeat.Cut.Ranked.read_noise
#print axioms StableHeat.Cut.Ranked.read_event

