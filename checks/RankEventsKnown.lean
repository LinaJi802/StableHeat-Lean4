import checks.RankEvents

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

lemma early_read (h : Early a I) (j i k t) :
    MeasurableSet[histories a t] (seenPositions a j i k I t) := by
  refine read_event (early_meas h j i k t) ?_
  intro c w p hp
  simp only [seenPositions,mem_ofPred_eq,seen_mark a j _ w hp,pickBy_mark a j _ w hp]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ht =>
    and_congr_right fun hu => ?_
  exact h.fixed (w,c) _ _ p ht (hu.trans_lt hp)

lemma seenPositions_iff (h : Candidates a j w S) (i k) (t : ℝ) (I c) :
    (w,c) ∈ positions a j i k I ∩ {o | byTwo a j k o ≤ ↑t} ↔
    (w,c) ∈ seenPositions a j i k I t := by
  constructor
  · rintro ⟨⟨hi,hk,ht,hI⟩,hc⟩
    have hx : (pick a j k w).1 ≤ t :=
      WithTop.coe_le_coe.mp ((exact_stop h hk c).symm.trans_le hc)
    have hy := (seen_iff h i t).mpr ⟨hi,le_trans (le_of_lt ht) hx⟩
    have hz := (seen_iff h k t).mpr ⟨hk,hx⟩
    refine ⟨hy,hz,?_⟩
    rw [pickBy_eq h hy,pickBy_eq h hz]
    exact ⟨ht,hx,hI⟩
  rintro ⟨hi,hk,he⟩
  obtain ⟨hi',_⟩ := (seen_iff h i t).mp hi
  obtain ⟨hk',hh⟩ := (seen_iff h k t).mp hk
  rw [pickBy_eq h hi,pickBy_eq h hk] at he
  exact ⟨⟨hi',hk',he.1,he.2.2⟩,(exact_stop h hk' c).trans_le (WithTop.coe_le_coe.mpr hh)⟩

lemma good_list (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    ∀ᵐ o ∂sample a, ∃ S, Candidates a j o.1 S :=
  Measure.quasiMeasurePreserving_fst.ae (candidates ha j)

theorem positions_known (ha : a ∈ Ioo (1:ℝ) 2) (h : Early a I) (j i k) :
    MeasurableSet[information a j k] (forget (sample a) ⁻¹' positions a j i k I) := by
  refine read_at_stop fun t => ⟨_,early_read h j i k t,?_⟩
  filter_upwards [good_list ha j] with o ho
  obtain ⟨S,hS⟩ := ho
  exact seenPositions_iff hS i k t I o.2

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.early_read
#print axioms StableHeat.Cut.Ranked.seenPositions_iff
#print axioms StableHeat.Cut.Ranked.good_list
#print axioms StableHeat.Cut.Ranked.positions_known

