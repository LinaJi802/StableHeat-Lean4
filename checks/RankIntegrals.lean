import checks.OneAcceptedRank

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

lemma rank_collect (h : Candidates a U.j o.1 S) (d μ B K i) (f : World → Mark → ℝ) :
    ENNReal.ofReal ((singleAccepted U a d μ B K i).indicator
      (fun z => f z.1 (slot a U.j i z)) o) =
      collect a U.j i o.1 (fun p => flag (accepted U a d μ B K o.1 o.2 p) *
        ENNReal.ofReal (f o.1 p)) := by
  rw [ofReal_rank,h.collect_pick]
  rfl

lemma rank_major (h : Candidates a U.j o.1 S) (d μ B K i) (f : World → Mark → ℝ) :
    ENNReal.ofReal ((singleAccepted U a d μ B K i).indicator
      (fun z => f z.1 (slot a U.j i z)) o) ≤
      ∫⁻ p, flag (accepted U a d μ B K o.1 o.2 p) * ENNReal.ofReal (f o.1 p) ∂N o.1 := by
  rw [rank_collect h]
  exact lintegral_mono fun _ => mul_le_of_le_one_left' (flag_le _)

variable (hs : Setup a d μ B K H U)
include hs

lemma finished_int (i) : Integrable (finished U a d μ B K i) (sample a) := by
  refine ⟨(finished_meas ..).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (finished_nn hs i)).mpr ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr
    ((terminal_mean hs).trans_ne (hs.toConditions.finite μ)))
  apply lintegral_mono_ae
  filter_upwards [good_list hs.ha U.j] with o ho
  obtain ⟨S,hS⟩ := ho
  exact rank_major hS d μ B K i (earned a d μ U.j)

lemma initialClaim_int (i) : Integrable (initialClaim U a d μ B K i) (sample a) := by
  refine ⟨(initialClaim_meas ..).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (initialClaim_nn hs i)).mpr ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (hs.toConditions.finite μ))
  apply lintegral_mono_ae
  filter_upwards [good_list hs.ha U.j] with o ho
  obtain ⟨S,hS⟩ := ho
  exact rank_major hS d μ B K i (U.massAt a d μ)

omit hs in
lemma restrict_last (i k) (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    valued a U.j i k I (lastMass U a d μ) =
      (positions a U.j i k I).indicator (finished U a d μ B K i) := by
  apply Set.indicator_congr
  intro o ho
  have hv : o ∈ singleAccepted U a d μ B K i := ⟨ho.1,(he _ _ _ ho.2.2.2).1⟩
  rw [finished,indicator_of_mem hv]
  rfl

lemma end_int (i k) (hi : Early a I) (he : ∀ o p q, I o p q → approvals U a d μ B K o p q) :
    Integrable (valued a U.j i k I (lastMass U a d μ)) (sample a) := by
  rw [restrict_last i k he]
  exact (finished_int hs i).indicator (positions_meas _ _ _ _ hi.borel)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.rank_collect
#print axioms StableHeat.Cut.Ranked.rank_major
#print axioms StableHeat.Cut.Ranked.finished_int
#print axioms StableHeat.Cut.Ranked.initialClaim_int
#print axioms StableHeat.Cut.Ranked.restrict_last
#print axioms StableHeat.Cut.Ranked.end_int

