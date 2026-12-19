import checks.RestartedPairTests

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

def request (a : ℝ) (j i k : ℕ) (A : Set Outcome) (I : Outcome → Mark → Mark → Prop)
    (o : Outcome) (p q : Mark) : Prop :=
  o ∈ A ∧ atRank a j i o.1 p ∧ atRank a j k o.1 q ∧ p.1 < q.1 ∧ I o p q

def insertEvent (a : ℝ) (j i k : ℕ) (A : Set Outcome) (I : Outcome → Mark → Mark → Prop)
    (c : Coins) (p q : Mark) : Set World :=
  {w | request a j i k A I (mark a (mark a w p) q,c) p q}

lemma request_borel (a j i k) (hm : MeasurableSet A) (hi : BorelEvent I) :
    BorelEvent (request a j i k A I) :=
  (hm.preimage measurable_fst).inter
    ((matRank a j i measurable_fst.fst measurable_snd.fst).inter
    ((matRank a j k measurable_fst.fst measurable_snd.snd).inter
    ((measurableSet_lt measurable_snd.fst.fst measurable_snd.snd.fst).inter hi)))

lemma request_past (hA : Trace a j k A) (hi : Early a I) (i) (ht : p.1 < q.1) (c : Coins) :
    MeasurableSet[flow a q.1] (insertEvent a j i k A I c p q) := by
  have hm : Measurable fun w => mark a (mark a w p) q :=
    madd (intensity a) (madd (intensity a) measurable_id' measurable_const) measurable_const
  refine ⟨(request_borel a j i k hA.meas hi.borel).read (hm.prodMk measurable_const)
    measurable_const measurable_const,?_⟩
  intro w r hr
  simp only [insertEvent,mem_ofPred_eq,mark_comm a w r p,mark_comm a (mark a w p) r q]
  let z : Outcome := (mark a (mark a w p) q,c)
  have he : I (mark a z.1 r,c) p q ↔ I z p q := hi.fixed z p q r ht hr
  unfold request
  simp only [atRank,index_insert a j _ (ht.le.trans hr.le),index_insert a j _ hr.le]
  change ((insertPoint a z r ∈ A) ∧ atRank a j i z.1 p ∧ atRank a j k z.1 q ∧
      p.1 < q.1 ∧ I (mark a z.1 r,c) p q) ↔ _
  rw [he]
  refine and_congr_left fun h' => ?_
  have ht' : atRankTime a j k z ≤ q.1 := by
    rw [← WithTop.coe_le_coe,clock_coe]
    exact clock_insert h'.2.1 c
  exact hA.after z r (ht'.trans_lt hr)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.request_borel
#print axioms StableHeat.Cut.Ranked.request_past

