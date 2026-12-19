import checks.PairInsertionTest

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

lemma two_pick (h : Candidates a j w S) (i k : ℕ) (Y : Mark → Mark → ℝ≥0∞) :
    (∫⁻ p, ∫⁻ q, flag (atRank a j i w p) * (flag (atRank a j k w q) * Y p q) ∂N w ∂N w) =
      flag (occurs a j i w) * (flag (occurs a j k w) * Y (pick a j i w) (pick a j k w)) := by
  have he (p) := lintegral_const_mul' (μ := N w) (flag (atRank a j i w p))
    (fun q => flag (atRank a j k w q) * Y p q) (flag_fin _)
  simp_rw [he]
  exact (h.collect_pick i (fun p => collect a j k w (Y p))).trans
    (congrArg (flag (occurs a j i w) * ·) (h.collect_pick k (Y (pick a j i w))))

def selectedValue (a : ℝ) (j i k : ℕ) (I : Outcome → Mark → Mark → Prop)
    (F : Outcome → Mark → Mark → ℝ≥0∞) (o : Outcome) :=
  flag (o ∈ positions a j i k I) * readPair a j i k F o

def entry (a : ℝ) (j i k : ℕ) (A : Set Outcome) (I : Outcome → Mark → Mark → Prop)
    (F : Outcome → Mark → Mark → ℝ≥0∞) (c : Coins) (w : World) (p q : Mark) :=
  flag (request a j i k A I (w,c) p q) * F (w,c) p q

lemma entry_count (h : Candidates a j w S) (i k A I F c) :
    (∫⁻ p, ∫⁻ q, entry a j i k A I F c w p q ∂N w ∂N w) =
      flag ((w,c) ∈ A) * selectedValue a j i k I F (w,c) := by
  let Y := fun p q : Mark => flag ((w,c) ∈ A ∧ p.1 < q.1 ∧ I (w,c) p q) * F (w,c) p q
  refine Eq.trans ?_ ((two_pick h i k Y).trans ?_)
  · exact lintegral_congr fun p => lintegral_congr fun q => by
      simp only [entry,request,Y,flag_and]
      ac_rfl
  simp only [selectedValue,readPair,positions,mem_ofPred_eq,slot,Y,flag_and]
  ac_rfl

lemma entry_meas (a j i k c) (hA : MeasurableSet A) (hi : BorelEvent I) (hf : BorelValue F) :
    jointM (entry a j i k A I F c) :=
  (mflag ((request_borel a j i k hA hi).read
    (measurable_fst.fst.prodMk measurable_const) measurable_fst.snd measurable_snd)).mul
    (hf.read (measurable_fst.fst.prodMk measurable_const) measurable_fst.snd measurable_snd)

lemma entry_zero (a j i k A I F c w p) : entry a j i k A I F c w p p = 0 := by
  rw [entry,no (fun h => lt_irrefl _ h.2.2.2.1),zero_mul]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.two_pick
#print axioms StableHeat.Cut.Ranked.entry_count
#print axioms StableHeat.Cut.Ranked.entry_meas
#print axioms StableHeat.Cut.Ranked.entry_zero

