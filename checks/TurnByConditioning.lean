import checks.MaskProduct

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

lemma assemble_law (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (assemble a j)
      (((arrivalLaw a j i).map (masked a j i)).prod uniform) (arrivalLaw a j i) := by
  refine ⟨assemble_meas ..,?_⟩
  rw [← (marked_product ha j i).map_eq,Measure.map_map (assemble_meas ..)
    (disassemble_meas ..),Measure.map_congr (recover_arrival ha j i),Measure.map_id]

lemma conditional_turn (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (turn a j i) (arrivalLaw a j i) (arrivalLaw a j i) := by
  have h := ((assemble_law ha j i).comp ((MeasurePreserving.id _).prod
    halfPeriod_preserves)).comp (marked_product ha j i)
  refine h.congr (mturn ..) ?_
  filter_upwards [ae_restrict_mem (moccurs a j i)] with ω ho
  simp only [Function.comp_apply,disassemble,Prod.map_fst,Prod.map_snd,id_eq,
    assemble,masked,puncture,percentile,turn,ite_eq_left (show occurs a j i ω from ho),
    replaceOne,mate,flip_quantile (zero_lt_one.trans ha.1)]

theorem turn_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (turn a j i) (Cloud.base a) (Cloud.base a) := by
  have he : turn a j i =ᵐ[(Cloud.base a).restrict {ω | occurs a j i ω}ᶜ] id := by
    filter_upwards [ae_restrict_mem (moccurs a j i).compl] with ω hω
    exact ite_eq_right (show ¬ occurs a j i ω from hω)
  have h := Measure.restrict_add_restrict_compl (μ := Cloud.base a) (moccurs a j i)
  refine ⟨mturn ..,?_⟩
  calc
    _ = Measure.map (turn a j i)
          (arrivalLaw a j i + (Cloud.base a).restrict {ω | occurs a j i ω}ᶜ) :=
      congrArg (Measure.map (turn a j i)) h.symm
    _ = _ := by
      rw [Measure.map_add _ _ (mturn ..),(conditional_turn ha j i).map_eq,
        Measure.map_congr he,Measure.map_id]
      exact h

theorem T_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (T a j i) (sample a) (sample a) :=
  (turn_by_conditioning ha j i).prod (MeasurePreserving.id coins)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.assemble_law
#print axioms StableHeat.Selection.Randomized.conditional_turn
#print axioms StableHeat.Selection.Randomized.turn_by_conditioning
#print axioms StableHeat.Selection.Randomized.T_by_conditioning

