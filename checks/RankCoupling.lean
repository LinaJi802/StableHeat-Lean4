import checks.RemovedInput
import checks.TurnByConditioning

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)
def coupledAt (a d : ℝ) (μ : State) (j i : ℕ) (ω : World) (r : ℝ) :=
  let z := removeRank a j i ω
  evolve a d (Selection.seed a d μ j z.2 z.1) r (future a z.1.1 ω)

def statesAt (a d : ℝ) (μ : State) (j i : ℕ) (ω : World) (r : ℝ) : States :=
  let t := (pick a j i ω).1 + r
  (Cut.state a d μ t ω,Cut.state a d μ t (turn a j i ω))

def BothOrientations (X Y : ℝ → States) :=
  (∀ r ≥ 0, X r = Y r) ∨ (∀ r ≥ 0, X r = (Y r).swap)

lemma ranked_alternatives (ha : 0 < a) (h : Candidates a j ω S)
    (ho : occurs a j i ω) (hr : ∀ q ∈ S, mark a (wipe q.1 ω) q = ω) :
    let z := removeRank a j i ω
    eligible a j z.1 ∧ future a z.1.1 z.2 = future a z.1.1 ω ∧
    future a z.1.1 (turn a j i ω) = future a z.1.1 ω ∧
    ((mark a z.2 (hiPoint a j z.1) = ω ∧ mark a z.2 (loPoint a j z.1) = turn a j i ω) ∨
     (mark a z.2 (hiPoint a j z.1) = turn a j i ω ∧ mark a z.2 (loPoint a j z.1) = ω)) := by
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
  dsimp only [removeRank]
  rw [h.pick_eq hp hi,h.turn_eq hp hi,replaceOne]
  have he := h.hit hp
  have hu := hr p hp
  have hv : future a p.1 (wipe p.1 ω) = future a p.1 ω := by
    have hi : future a p.1 (mark a (wipe p.1 ω) p) = future a p.1 (wipe p.1 ω) := by
      rw [future,future,mark,add_N,recent_add,ite_eq_right (lt_irrefl p.1)]
    rw [hu] at hi
    exact hi.symm
  refine ⟨he,hv,?_,?_⟩
  · refine Eq.trans ?_ hv
    rw [future,future,mark,add_N,recent_add,
      ite_eq_right (show ¬p.1 < (mate a j p).1 from lt_irrefl p.1)]
  rcases (full_pair ha he).2.2 with ⟨e,f⟩|⟨e,f⟩
  · exact Or.inl ⟨(congrArg (mark a (wipe p.1 ω)) e.symm).trans hu,
      congrArg (mark a (wipe p.1 ω)) f.symm⟩
  exact Or.inr ⟨congrArg (mark a (wipe p.1 ω)) f.symm,
      (congrArg (mark a (wipe p.1 ω)) e.symm).trans hu⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.ranked_alternatives

