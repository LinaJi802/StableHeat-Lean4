import checks.RestartNoise

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

/-- Two coordinates of the record, with the upper path first. -/
abbrev Side := Bool

namespace Side

abbrev high : Side := false
abbrev low : Side := true

def pick {E : Type*} (j : Side) (x y : E) : E :=
  match j with
  | false => x
  | true => y

def view (j : Side) (R : Record) := j.pick R.1 R.2.1

variable (j : Side)

lemma mview : Measurable j.view := by
  cases j
  · exact measurable_fst
  exact measurable_snd.fst

lemma view_encode (N : Noise a P ℱ) (X Y) (w) :
    j.view (encode N X Y w) = recordState (j.pick X Y) w := by cases j <;> rfl

/-- Raw, adapted version before any completion of the filtration. -/
def seen : Path Record := fun t R => (Skeleton.right t).limUnder (j.view R)

lemma mseen (t : ℝ) : Measurable[history.rightCont t] (j.seen t) := by
  intro A hA
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun s =>
    MeasurableSpace.measurableSet_iInf.mpr fun hs => ?_
  have he : j.seen t = fun R => (Skeleton.right t).limUnder (j.view (past s R)) := by
    funext R
    have hh : j.view R =ᶠ[Skeleton.right t] j.view (past s R) := by
      have hh : {q : ℚ | (q:ℝ) ≤ s} ∈ Skeleton.right t :=
        tendsto_comap (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hs))
      filter_upwards [hh] with q hq
      cases j <;> exact (ite_eq_left (show (q:ℝ) ≤ s from hq)).symm
    unfold seen limUnder
    rw [map_congr hh]
  rw [he]
  let _ := history s
  exact (StronglyMeasurable.limUnder (l := Skeleton.right t)
    (f := fun q R => j.view (past s R) q)
    (fun q => ((measurable_pi_apply q).comp (j.mview.comp (past_read s))).stronglyMeasurable)
    ).measurable hA

def trace : Path Record := fun t R => readState (j.view R) t

lemma trace_joint : Measurable (fun p : Record × ℝ => j.trace p.2 p.1) :=
  readState_joint.comp ((j.mview.comp measurable_fst).prodMk measurable_snd)

lemma mtrace (t : ℝ) : Measurable (j.trace t) := (mreadState t).comp j.mview

lemma seen_eq {R : Record} (h : works (j.view R)) (t : ℝ) : j.seen t R = j.trace t R := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact (ite_eq_left (t := (Skeleton.right t).limUnder (j.view R))
    (e := (default : State)) (show Skeleton.regular (j.view R) from h)).symm

end Side

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.mseen
#print axioms StableHeat.Restart.Side.trace_joint
#print axioms StableHeat.Restart.Side.seen_eq

