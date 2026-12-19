import checks.MomentAtWindow

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Joint measurable versions for Bᵤ and the truncated ratio. -/
namespace Windows

variable {Ω : Type*} {Q Q' : Windows Ω} {w₀ : Ω} {u S : ℝ}

namespace Borel
variable [MeasurableSpace Ω] (H : Q.Borel)
include H

lemma active_meas (a b L M) :
    MeasurableSet {q : Ω × ℝ | active a b L M (Q.T q.1) q.2 (Q.Y q.1) (Q.logPi q.1) (Q.J q.1)} := by
  have hχ : Measurable (fun q : Ω × ℝ => chi (price a b) (q.2-L) (Q.J q.1) q.2) :=
    measurable_const.max (measurable_const.sub ((H.debit_meas L).div_const _))
  exact (H.gate_meas L M).inter ((measurableSet_lt measurable_snd (H.time.comp measurable_fst)).inter
    (measurableSet_lt (measurable_const (a := (0:ℝ))) hχ))

lemma charged_meas (a b L M) : Measurable (Function.uncurry (Q.charged a b L M)) :=
  Measurable.ite (H.active_meas a b L M) H.log.exp measurable_const

lemma kept_meas (a b L M) : Measurable (Function.uncurry (Q.kept a b L M)) :=
  Measurable.ite ((H.active_meas a b L M).inter
    ((measurableSet_le H.log.exp measurable_const).inter
      (measurableSet_le measurable_const H.last))) measurable_const measurable_const

end Borel

lemma Same.accounts (H : Same Q Q' w₀ S)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hS : l-1 ≤ S)
    (hu : u ∈ Ioo (l/2+L) (l-1)) (a b M) :
    Q'.charged a b L M w₀ u = Q.charged a b L M w₀ u ∧
    Q'.kept a b L M w₀ u = Q.kept a b L M w₀ u := by
  have ht := hu.2.le.trans hS
  have h₁ : u-L ∈ Icc 0 S := ⟨by linarith [hu.1],(sub_le_self _ hL).trans ht⟩
  have h₂ : u ∈ Icc 0 S := ⟨by linarith [hu.1],ht⟩
  have he : debit (u-L) (Q'.J w₀) u = debit (u-L) (Q.J w₀) u := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    rw [consume,consume,H.cost ⟨h₁.1.trans hv.1.le,hv.2.trans ht⟩]
  simp only [charged,kept,retained,account,accepted,active,gate,H.time,H.old h₁,H.log h₁,H.log h₂,
    H.last h₂,chi,room,he]
  exact ⟨same_if,same_if⟩

end Windows

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Windows.Borel.active_meas
#print axioms StableHeat.Growth.Sampling.Windows.Borel.kept_meas
#print axioms StableHeat.Growth.Sampling.Windows.Same.accounts

