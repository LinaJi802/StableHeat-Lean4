import checks.NoiseLayers

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

def truncate (A : Set Mark) (l : Layers) : Layers := fun i => (l i).restrict A

lemma mtruncate {A : Set Mark} (hm : MeasurableSet A) : Measurable (truncate A) := by
  refine Measurable.of_eval fun i => Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  change Measurable (fun l : Layers => ((l i : Measure Mark).restrict A) B)
  simp only [Measure.restrict_apply hB]
  exact (Measure.measurable_coe (hB.inter hm)).comp
    (measurable_subtypeVal.comp (measurable_pi_apply i))

lemma joined {A : Set Mark} (hm : MeasurableSet A) (l : Layers) :
    joinLayers (truncate A l) = (joinLayers l).restrict A := (Measure.restrict_sum _ hm).symm

lemma truncate_layers {ν : Measure Mark} (h : locallyFinite a ν) {A : Set Mark}
    (hm : MeasurableSet A) : truncate A (layers a ν) = layers a (ν.restrict A) := by
  funext i
  apply Subtype.ext
  change (piece (part a i) ν : Measure Mark).restrict A =
    (piece (part a i) (ν.restrict A) : Measure Mark)
  have hf : ν.restrict A (part a i) < ∞ :=
    (Measure.le_iff'.mp Measure.restrict_le_self _).trans_lt (h i)
  rw [piece_eq (h i),piece_eq hf,Measure.restrict_restrict hm,
    Measure.restrict_restrict (mpart a i),inter_comm]

def bygone (t : ℝ) := {p : Mark | p.1 ∈ Ioc 0 t}

lemma mbygone (t) : MeasurableSet (bygone t) := measurable_fst measurableSet_Ioc

def cutSheet (t : ℝ) (V : Sheet) : Sheet := fun q => if (q:ℝ) ≤ t then V q else 0

lemma mcut (t : ℝ) : Measurable (cutSheet t) := by
  refine Measurable.of_eval fun i => ?_
  unfold cutSheet
  split_ifs
  · exact measurable_pi_apply _
  exact measurable_const

def past (t : ℝ) (R : Record) : Record :=
  (cutSheet t R.1,cutSheet t R.2.1,truncate (bygone t) R.2.2)

lemma mpast (t) : Measurable (past t) :=
  ((mcut t).comp measurable_fst).prodMk (((mcut t).comp measurable_snd.fst).prodMk
    ((mtruncate (mbygone t)).comp measurable_snd.snd))

lemma past_twice (h : s ≤ t) : past s ∘ past t = past s := by
  have hu (V : Sheet) : cutSheet s (cutSheet t V) = cutSheet s V := by
    funext q
    by_cases hq : (q:ℝ) ≤ s
    · simp only [cutSheet,ite_eq_left hq,ite_eq_left (hq.trans h)]
    simp only [cutSheet,ite_eq_right hq]
  have hs : bygone s ⊆ bygone t := fun _ hx => Ioc_subset_Ioc_right h hx
  funext R
  simp only [past,comp_apply,hu,Prod.mk.injEq,true_and]
  funext n
  exact Subtype.ext (Measure.restrict_restrict_of_subset hs)

/-- The uncompleted filtration of the two recorded states and point measure. -/
def history : Filtration ℝ (inferInstance : MeasurableSpace Record) where
  seq t := MeasurableSpace.comap (past t) inferInstance
  mono' s t h := by
    have ht : Measurable[MeasurableSpace.comap (past t) inferInstance] (past t) :=
      fun D hd => ⟨D,hd,rfl⟩
    have hm := (mpast s).comp ht
    rw [past_twice h] at hm
    exact hm.comap_le
  le' t := (mpast t).comap_le

lemma past_read (t) : Measurable[history t] (past t) := fun D hd => ⟨D,hd,rfl⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.truncate_layers
#print axioms StableHeat.Restart.past_twice
#print axioms StableHeat.Restart.past_read

