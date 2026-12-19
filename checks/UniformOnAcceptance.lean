import checks.SameDecision

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

/-- Uniform distribution at a fixed accepted index, for every deterministic
sequence of coins. The statement also covers an acceptance event of mass zero. -/
theorem accepted_percentile (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ C K i u)
    (hB : MeasurableSet B) :
    arrivalLaw a U.j i {ω | percentile a U.j i ω ∈ B ∧
        accepted U a d μ C K ω u (pick a U.j i ω)} =
      uniform B * arrivalLaw a U.j i {ω | accepted U a d μ C K ω u (pick a U.j i ω)} := by
  have hm := readDecision_meas U a d μ C K u
  have he := masked_factor ha U.j i hB (V := fun r => flag (readDecision U a d μ C K u r))
    (mflag hm)
  simp_rw [← flag_and] at he
  have hv := (masked_meas a U.j i) hm
  rw [flag_integral _ (I := fun ω => percentile a U.j i ω ∈ B ∧
      readDecision U a d μ C K u (masked a U.j i ω))
      (((percentile_meas a U.j i) hB).inter hv),
    flag_integral _ (I := fun ω => readDecision U a d μ C K u (masked a U.j i ω)) hv] at he
  have hh := readDecision_eq ha U d μ C K i
  refine Eq.trans (measure_congr ?_) (he.trans (congrArg (uniform B * ·) (measure_congr ?_)))
  · filter_upwards [hh] with ω h
    exact and_congr Iff.rfl (h u).symm
  filter_upwards [hh] with ω h
  exact h u

def acceptedIndex (U : Rule) (a d : ℝ) (μ : State) (C K : ℝ) (i : ℕ) :=
  {o : Outcome | occurs a U.j i o.1 ∧ accepted U a d μ C K o.1 o.2 (pick a U.j i o.1)}

lemma acceptedIndex_meas (U a d μ C K i) : MeasurableSet (acceptedIndex U a d μ C K i) :=
  (measurable_fst (moccurs a U.j i)).inter
    (maccepted U a d μ C K measurable_fst measurable_snd ((mpick ..).comp measurable_fst))

theorem uniform_on_acceptance (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i)
    (hB : MeasurableSet B) :
    sample a ((acceptedIndex U a d μ C K i) ∩ {o | percentile a U.j i o.1 ∈ B}) =
      uniform B * sample a (acceptedIndex U a d μ C K i) := by
  have he := acceptedIndex_meas U a d μ C K i
  have hm : MeasurableSet {o : Outcome | percentile a U.j i o.1 ∈ B} :=
    ((percentile_meas a U.j i).comp measurable_fst) hB
  rw [sample,Measure.prod_apply_symm (he.inter hm),Measure.prod_apply_symm he,← lintegral_const_mul' _ _
      (measure_ne_top uniform B)]
  refine lintegral_congr fun u => ?_
  have h := accepted_percentile ha U d μ C K i u hB
  rw [arrivalLaw,Measure.restrict_apply' (moccurs ..),Measure.restrict_apply' (moccurs ..)] at h
  refine Eq.trans (congrArg (Cloud.base a) ?_) (h.trans (congrArg (uniform B * ·)
    (congrArg (Cloud.base a) ?_)))
  all_goals
    ext ω
    simp only [acceptedIndex,mem_preimage,mem_inter_iff,mem_ofPred_eq]
    tauto

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.accepted_percentile
#print axioms StableHeat.Selection.Randomized.acceptedIndex_meas
#print axioms StableHeat.Selection.Randomized.uniform_on_acceptance

