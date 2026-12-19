import checks.WindowBorel

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Jointly measurable versions of the translated initial cost and
the drift loss, with the two window endpoints both varying. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Windows Ω} {u : ℝ}

lemma measurable_flag {T : Ω → ℝ} (ht : Measurable T) (l) :
    Measurable (fun w => earlyFlag l (T w)) :=
  Measurable.ite (measurableSet_lt ht measurable_const) measurable_const measurable_const

namespace Windows.Borel
variable (H : Q.Borel)
include H

lemma prior_meas (l L) :
    Measurable (fun q : Ω × ℝ => prior l L (Q.T q.1) (Q.Y q.1) (Q.logPi q.1) q.2) := by
  have ht : Measurable (fun q : Ω × ℝ => q.2-L) := measurable_snd.sub measurable_const
  have hm := measurable_fst.prodMk ht
  have hs : MeasurableSet {q : Ω × ℝ | q.2-L ∈ Ioc (l/2) (Q.T q.1)} :=
    (measurableSet_lt measurable_const ht).inter (measurableSet_le ht (H.time.comp measurable_fst))
  have hh : Measurable (fun q : Ω × ℝ => atRisk (Q.Y q.1) (Q.logPi q.1) (q.2-L)) :=
    (measurable_const.max (H.old.comp hm)).add (measurable_const.max (H.log.comp hm))
  convert hh.indicator hs using 1
  funext q
  simp only [prior,indicator,mem_ofPred_eq]
  by_cases he : q.2-L ∈ Ioc (l/2) (Q.T q.1) <;> simp only [he,ite_true,ite_false]

lemma loss_meas (a C b l L) :
    Measurable (fun q : Ω × ℝ => loss a C b l L (Q.T q.1) (Q.J q.1) q.2) := by
  have hi : Measurable (Function.uncurry
      (fun q : Ω × ℝ => lossRateAt a C b L q.2 (Q.J q.1))) := by
    have h₁ : Measurable (fun q : (Ω × ℝ) × ℝ => consume (Q.J q.1.1) q.2) :=
      measurable_const.add (H.cost.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (h₁.mul ((kernel_meas a C b L).comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).div_const _
  simp_rw [loss_eq]
  exact measurable_interval hi measurable_const (H.time.comp measurable_fst)

lemma spent_meas (a C b l L D R) :
    Measurable (Function.uncurry (Q.spent a C b l L D R)) :=
  ((measurable_const.mul ((measurable_flag H.time l).comp measurable_fst)).add
    (measurable_const.mul ((H.prior_meas l L).div_const R))).add (H.loss_meas a C b l L)

end Windows.Borel

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.measurable_flag
#print axioms StableHeat.Growth.Sampling.Windows.Borel.spent_meas

