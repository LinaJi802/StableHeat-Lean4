import checks.SingleRankReading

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

lemma initial_known (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K i) :
    Measurable[information a U.j i] (liftValue a (initialClaim U a d μ B K i)) := by
  intro E hE
  let V := fun o : Outcome => fun p : Mark =>
    accepted U a d μ B K o.1 o.2 p ∧ U.massAt a d μ o.1 p ∈ E
  have hm : MeasurableSet[information a U.j i] (forget (sample a) ⁻¹' present a U.j i V) := by
    refine present_known ha _ _ ((maccepted _ _ _ _ _ _ measurable_fst.fst
      measurable_fst.snd measurable_snd).inter ((U.mmassAt _ _ _ measurable_fst.fst
      measurable_snd) hE)) ?_
    intro o p r hr
    refine and_congr (accepted_before _ _ _ _ _ _ _ _ hr.le) ?_
    simp only [insertPoint,Rule.massAt,wipe_insert,ite_eq_right hr.ne',
      Selection.pre,Cut.density,Cut.limit_before _ _ _ _ _ _ _ hr.le]
  unfold liftValue initialClaim
  by_cases hz : (0:ℝ) ∈ E
  · refine ((accepted_known ha U d μ B K i).compl.union hm).congr ?_
    ext o
    by_cases h : forget (sample a) o ∈ singleAccepted U a d μ B K i
    · rw [mem_preimage,indicator_of_mem h,mem_union,mem_compl_iff,mem_preimage,or_iff_right (not_not.mpr h)]
      exact ⟨fun he => he.2.2,fun he => ⟨h.1,h.2,he⟩⟩
    rw [mem_preimage,indicator_of_notMem h]
    exact iff_of_true (Or.inl h) hz
  refine hm.congr ?_
  ext o
  by_cases h : forget (sample a) o ∈ singleAccepted U a d μ B K i
  · rw [mem_preimage,mem_preimage,indicator_of_mem h]
    exact ⟨fun he => he.2.2,fun he => ⟨h.1,h.2,he⟩⟩
  rw [mem_preimage,mem_preimage,indicator_of_notMem h]
  exact iff_of_false (fun he => h ⟨he.1,he.2.1⟩) hz

variable (hs : Setup a d μ B K H U)
include hs

lemma initial_at_stop (i) :
    (law a)[liftValue a (initialClaim U a d μ B K i) | information a U.j i] =
      liftValue a (initialClaim U a d μ B K i) :=
  condExp_of_stronglyMeasurable (information_le a U.j i)
    (initial_known hs.ha U d μ B K i).stronglyMeasurable (lift_integrable (initialClaim_int hs i))

lemma paid_mean (i) :
    (∫ o, finished U a d μ B K i o ∂sample a) =
      ∫ o, initialClaim U a d μ B K i o ∂sample a := by
  have hb := one_paid hs (full_trace a U.j i)
  rw [Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (finished_int hs i) (finished_nn hs i),
    ← ofReal_integral_eq_lintegral_ofReal (initialClaim_int hs i) (initialClaim_nn hs i)] at hb
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (finished_nn hs i))
    (integral_nonneg_of_ae (initialClaim_nn hs i))).mp hb

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.initial_known
#print axioms StableHeat.Cut.Ranked.initial_at_stop
#print axioms StableHeat.Cut.Ranked.paid_mean

