import checks.ErasedPointLaw
import checks.HalfPeriod

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}
open Manuscript.Marks (rank rank_meas rank_borel)

abbrev arrivalLaw (a : ℝ) (j i : ℕ) := (Cloud.base a).restrict {ω | occurs a j i ω}

def disassemble (a : ℝ) (j i : ℕ) (ω : World) :=
  (masked a j i ω,percentile a j i ω)

lemma disassemble_meas (a j i) : Measurable (disassemble a j i) :=
  (masked_meas a j i).prodMk (percentile_meas a j i)

theorem marked_product (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (disassemble a j i) (arrivalLaw a j i)
      (((arrivalLaw a j i).map (masked a j i)).prod uniform) := by
  refine ⟨disassemble_meas ..,(Measure.prod_eq ?_).symm⟩
  intro D B hD hB
  rw [Measure.map_apply (disassemble_meas ..) (hD.prod hB),Measure.map_apply (masked_meas ..) hD]
  have hh := masked_factor ha j i hB (V := fun r => flag (r ∈ D)) (mflag hD)
  simp_rw [← flag_and] at hh
  rw [flag_integral _ (I := fun ω => percentile a j i ω ∈ B ∧ masked a j i ω ∈ D)
    (((percentile_meas a j i) hB).inter ((masked_meas a j i) hD)),
    flag_integral _ (I := fun ω => masked a j i ω ∈ D) ((masked_meas a j i) hD)] at hh
  rw [mul_comm]
  refine Eq.trans (congrArg (arrivalLaw a j i) ?_) hh
  exact Set.ext fun ω => and_comm

def assemble (a : ℝ) (j : ℕ) (r : Punctured × ℝ) :=
  mark a r.1.1 (r.1.2.1,r.1.2.2,Manuscript.Marks.quantile a j r.2)

lemma assemble_meas (a j) : Measurable (assemble a j) := by
  have hq : Measurable (Manuscript.Marks.quantile a j) := by
    unfold Manuscript.Marks.quantile
    fun_prop
  exact madd _ measurable_fst.fst (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.prodMk (hq.comp measurable_snd)))

lemma recover_arrival (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    assemble a j ∘ disassemble a j i =ᵐ[arrivalLaw a j i] id := by
  filter_upwards [ae_restrict_mem (moccurs a j i),ae_restrict_of_ae (candidates ha j),
    ae_restrict_of_ae (candidates_restore a j)] with ω ho hc hr
  obtain ⟨S,h⟩ := hc
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
  have he := (h.hit hp).2
  have ha' := zero_lt_one.trans ha.1
  rw [← Manuscript.Marks.band_eq ha'] at he
  simp only [Function.comp_apply,assemble,disassemble,masked,puncture,percentile,
    h.pick_eq hp hi,Manuscript.Marks.inverse_left ha' he,id_eq]
  exact hr S h p hp

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.disassemble_meas
#print axioms StableHeat.Selection.Randomized.marked_product
#print axioms StableHeat.Selection.Randomized.assemble_meas
#print axioms StableHeat.Selection.Randomized.recover_arrival

