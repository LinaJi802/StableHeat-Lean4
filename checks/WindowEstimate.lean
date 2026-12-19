import checks.LogControl

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Combine the two estimates before taking expectations. -/

def allowance (l c K k B x : ℝ) :=
  20*l + c⁻¹*(B+K*(2*l)) + 4*(x+k*(20*l))

def noisePart (l c t : ℝ) (Y L dY dL : ℝ → ℝ) :=
  c⁻¹ * fluctuation 0 t Y dY + 4 * fluctuation (l/2) t L dL

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}
namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

theorem estimate (ht : t ∈ Icc 0 T) (hh : Y 0 ≤ b)
    (h₁ : IntegrableOn dY (Ioc 0 t)) (h₂ : IntegrableOn dL (Ioc (l/2) t)) :
    IntegrableOn (occupation Y L' j) (Ioc (l/2) t) ∧
    acc l t (occupation Y L' j) ∈
      Icc 0 (allowance l c K k b (L' (l/2)) + noisePart l c t Y L' dY dL) := by
  obtain ⟨hi,hu⟩ := H.old_bound ht h₁
  obtain ⟨hj,hv⟩ := H.log_bound ht h₂
  obtain ⟨hk,hw⟩ := H.cost_bound ht
  have hm : IntegrableOn (fun _ => (1:ℝ)) (Ioc (l/2) t) := integrableOn_const (by simp)
  have hn := unit_cap (show 0 ≤ l/2 by linarith [H.large]) ht.1
  have ho := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr H.force.le)
  refine ⟨((hm.add hi).add hj).add hk,
    integral_nonneg_of_ae ((H.positive ht).mono fun _ h => zero_le_one.trans h),?_⟩
  have he : acc l t (occupation Y L' j) =
      ((∫ _ in Ioc (l/2) t, (1:ℝ)) + acc l t Y) + acc l t L' + acc l t j := by
    unfold acc occupation
    have h₃ : IntegrableOn (fun v => 1+Y v) (Ioc (l/2) t) := hm.add hi
    have h₄ : IntegrableOn (fun v => 1+Y v+L' v) (Ioc (l/2) t) := h₃.add hj
    rw [integral_add h₄ hk,integral_add h₃ hj,integral_add hm hi]
  rw [he,allowance,noisePart]
  linarith only [hu,hv,hw,hn,ho,ht.2,H.horizon.2]

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.WindowControl.estimate

