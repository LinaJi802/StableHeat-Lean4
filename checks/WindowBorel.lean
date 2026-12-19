import checks.ActualScreen

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Joint measurability for the windowed payoff and the cumulative charges. -/

lemma measurable_interval {I : Type*} [MeasurableSpace I] {F : I → ℝ → ℝ} {S T : I → ℝ}
    (hf : Measurable (Function.uncurry F)) (hs : Measurable S) (ht : Measurable T) :
    Measurable (fun b => ∫ t in Ioc (S b) (T b), F b t) := by
  let A := {q : I × ℝ | q.2 ∈ Ioc (S q.1) (T q.1)}
  have ha : MeasurableSet A := (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (ht.comp measurable_fst))
  suffices he : (fun b => ∫ t in Ioc (S b) (T b), F b t) =
      (fun b => ∫ t, A.indicator (Function.uncurry F) (b,t)) by
    rw [he]
    exact ((hf.indicator ha).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  funext b
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases he : t ∈ Ioc (S b) (T b)
  · rw [indicator_of_mem (show (b,t) ∈ A from he),indicator_of_mem he]; rfl
  rw [indicator_of_notMem (show (b,t) ∉ A from he),indicator_of_notMem he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Windows Ω} {u : ℝ}

structure Windows.Borel (Q : Windows Ω) : Prop where
  time : Measurable Q.T
  old : Measurable (Function.uncurry Q.Y)
  log : Measurable (Function.uncurry Q.logPi)
  cost : Measurable (Function.uncurry Q.J)
  last : Measurable (Function.uncurry Q.terminal)

namespace Windows.Borel
variable (H : Q.Borel)
include H

lemma debit_meas (L) :
    Measurable (fun q : Ω × ℝ => debit (q.2-L) (Q.J q.1) q.2) := by
  refine measurable_interval (F := fun q : Ω × ℝ => consume (Q.J q.1)) ?_
    (measurable_snd.sub measurable_const) measurable_snd
  exact measurable_const.add (H.cost.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

lemma gate_meas (L R) :
    MeasurableSet {q : Ω × ℝ | gate L (Q.T q.1) R (Q.Y q.1) (Q.logPi q.1) q.2} := by
  have ht : Measurable (fun q : Ω × ℝ => q.2-L) := measurable_snd.sub measurable_const
  have hm := measurable_fst.prodMk ht
  exact (measurableSet_lt ht (H.time.comp measurable_fst)).inter
    ((measurableSet_le (H.old.comp hm) measurable_const).inter
      (measurableSet_le (H.log.comp hm) measurable_const))

lemma paid_meas (a b L R) : Measurable (Function.uncurry (Q.paid a b L R)) := by
  have hχ : Measurable (fun q : Ω × ℝ => chi (price a b) (q.2-L) (Q.J q.1) q.2) :=
    measurable_const.max (measurable_const.sub ((H.debit_meas L).div_const _))
  exact Measurable.ite ((H.gate_meas L R).inter (measurableSet_lt measurable_snd
    (H.time.comp measurable_fst))) (hχ.mul H.last) measurable_const

end Windows.Borel

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.measurable_interval
#print axioms StableHeat.Growth.Sampling.Windows.Borel.paid_meas

