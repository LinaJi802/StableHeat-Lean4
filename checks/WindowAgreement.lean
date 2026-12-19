import checks.BorelCharges

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Agreement on the physical horizon suffices for equality of the
payoff and the loss. Arbitrary extensions outside it disappear. -/

lemma same_if {p : Prop} {x y : ℝ} {i j : Decidable p} :
    @ite ℝ p i x y = @ite ℝ p j x y := by rw [Subsingleton.elim i j]

namespace Windows
variable {Ω : Type*} {Q Q' : Windows Ω} {w₀ : Ω} {u S : ℝ}

structure Same (Q Q' : Windows Ω) (w : Ω) (S : ℝ) : Prop where
  time : Q'.T w = Q.T w
  old : EqOn (Q'.Y w) (Q.Y w) (Icc 0 S)
  log : EqOn (Q'.logPi w) (Q.logPi w) (Icc 0 S)
  cost : EqOn (Q'.J w) (Q.J w) (Icc 0 S)
  last : EqOn (Q'.terminal w) (Q.terminal w) (Icc 0 S)

namespace Same
variable (H : Same Q Q' w₀ S)
include H

lemma paid (hl : 0 ≤ l) (hL : 0 ≤ L) (hS : l-1 ≤ S)
    (hu : u ∈ Ioo (l/2+L) (l-1)) (a b R) :
    Q'.paid a b L R w₀ u = Q.paid a b L R w₀ u := by
  have ht := hu.2.le.trans hS
  have h₁ : u-L ∈ Icc 0 S := ⟨by linarith [hu.1],(sub_le_self _ hL).trans ht⟩
  have h₂ : u ∈ Icc 0 S := ⟨by linarith [hu.1],ht⟩
  have he : debit (u-L) (Q'.J w₀) u = debit (u-L) (Q.J w₀) u := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    rw [consume,consume,H.cost ⟨h₁.1.trans hv.1.le,hv.2.trans ht⟩]
  simp only [Windows.paid,yieldAt,gate,H.time,H.old h₁,H.log h₁,H.last h₂,chi,room,he]
  exact same_if

lemma spent (hl : 0 ≤ l) (hL : 0 ≤ L) (hS : l-1 ≤ S)
    (ht : Q.T w₀ ≤ S) (hu : u ∈ Ioo (l/2+L) (l-1)) (a C b D R) :
    Q'.spent a C b l L D R w₀ u = Q.spent a C b l L D R w₀ u := by
  have h₁ : u-L ∈ Icc 0 S := ⟨by linarith [hu.1],(sub_le_self _ hL).trans (hu.2.le.trans hS)⟩
  have hp : prior l L (Q.T w₀) (Q'.Y w₀) (Q'.logPi w₀) u =
      prior l L (Q.T w₀) (Q.Y w₀) (Q.logPi w₀) u := by
    simp only [prior,indicator,atRisk,H.old h₁,H.log h₁]
  have hf : loss a C b l L (Q.T w₀) (Q'.J w₀) u = loss a C b l L (Q.T w₀) (Q.J w₀) u := by
    rw [loss_eq,loss_eq]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    rw [lossRateAt,lossRateAt,consume,consume,H.cost ⟨by linarith [hv.1],hv.2.trans ht⟩]
  rw [Windows.spent,Windows.spent,waste,waste,H.time,hp,hf]

end Same
end Windows

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Windows.Same.paid
#print axioms StableHeat.Growth.Sampling.Windows.Same.spent

