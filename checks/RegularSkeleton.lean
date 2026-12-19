import checks.LocalOscillation

noncomputable section
namespace StableHeat.Restart.Skeleton
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Metric
variable {E : Type} [MetricSpace E] {F : ℚ → E} {X : ℝ → E} {t ε : ℝ}

def size (k : ℕ) : ℝ := 1/(k+1)
lemma size_pos (k) : 0 < size k := by unfold size; positivity

def regular (F : ℚ → E) := ∀ T k : ℕ, ∃ D : Finset Box,
  Icc (-(T:ℝ)) T ⊆ ⋃ B ∈ D, interval B ∧ ∀ B ∈ D, control F (size k) B

theorem regular_of_cadlag (hc : IsCadlag X) : regular (fun r => X r) := by
  classical
  intro T k
  let C := {B | control (fun r => X r) (size k) B}
  have hh : Icc (-(T:ℝ)) T ⊆ ⋃ i : C, interval i.val := by
    intro t _
    obtain ⟨B,hB,he⟩ := local_control hc (size_pos k) t
    exact mem_iUnion.mpr ⟨⟨B,he⟩,hB⟩
  obtain ⟨D,hD⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) hh
  refine ⟨D.image Subtype.val,fun t ht => ?_,?_⟩
  · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hD ht)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,h⟩
  intro B hB
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
  exact i.property

lemma around (hf : regular F) (he : 0 < ε) (t : ℝ) :
    ∃ B, t ∈ interval B ∧ control F ε B := by
  obtain ⟨T,hT⟩ := exists_nat_gt |t|
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds he)).exists
  obtain ⟨D,hD,hd⟩ := hf T k
  obtain ⟨B,hB,hb⟩ := mem_iUnion₂.mp (hD (abs_le.mp hT.le))
  refine ⟨B,hb,fun x y z hx hz hxy hyz => ?_⟩
  exact (hd B hB x y z hx hz hxy hyz).imp (fun h => h.trans hk.le) (fun h => h.trans hk.le)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma control_meas (ε B) : MeasurableSet {F : ℚ → E | control F ε B} := by
  simp only [control,ofPred_forall,ofPred_or]
  have hm (q : ℚ) : Measurable (fun f : ℚ → E => f q) := measurable_pi_apply _
  refine MeasurableSet.iInter (fun x => MeasurableSet.iInter (fun y =>
    MeasurableSet.iInter (fun z => ?_)))
  repeat' (apply MeasurableSet.iInter; intro)
  exact (measurableSet_le ((hm _).dist (hm _))
    measurable_const).union (measurableSet_le
      ((hm _).dist (hm _)) measurable_const)

theorem regular_meas : MeasurableSet {F : ℚ → E | regular F} := by
  simp only [regular,ofPred_forall,ofPred_exists,ofPred_and]
  apply MeasurableSet.iInter
  intro T
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro D
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun B =>
    MeasurableSet.iInter fun _ => control_meas _ _)
  exact MeasurableSet.const _

end StableHeat.Restart.Skeleton

#print axioms StableHeat.Restart.Skeleton.regular_of_cadlag
#print axioms StableHeat.Restart.Skeleton.around
#print axioms StableHeat.Restart.Skeleton.regular_meas

