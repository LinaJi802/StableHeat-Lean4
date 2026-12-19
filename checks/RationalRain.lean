import checks.FutureSigma

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {Q : Measure Record} {A : Set Record} {f : Mark → ℝ}

lemma factorized.indep [IsProbabilityMeasure Q] (h : factorized a s Q) :
    Indep (history s) (going s) Q := by
  rw [going,indep_law _ ((later_meas s).comp mmarks)]
  have hh := h.conditional (MeasurableSet.univ : MeasurableSet[history s] univ)
  rw [Measure.restrict_univ,measure_univ,one_smul] at hh
  intro A hA
  rw [hh]
  exact h.conditional hA

def OnRationals (a : ℝ) (Q : Measure Record) :=
  ∀ r : ℚ, 0 ≤ (r:ℝ) → factorized a r Q

lemma OnRationals.free [IsProbabilityMeasure Q] (h : OnRationals a Q) (hs : 0 ≤ s) :
    Indep (history.rightCont s) (going s) Q := by
  rw [going_exact]
  apply Indep.symm
  refine indep_iSup_of_directed_le (fun q : Above s => ?_)
    (fun q => ((later_meas _).comp mmarks).comap_le) (history.rightCont.le _)
    (going_directed s)
  apply indep_of_indep_of_le_right (h q.val (hs.trans q.2.le)).indep.symm
  rw [Filtration.rightCont_eq]
  exact iInf_le_of_le q.val (iInf_le _ q.2)

end StableHeat.Restart

#print axioms StableHeat.Restart.factorized.indep
#print axioms StableHeat.Restart.OnRationals.free

