import checks.WindowKernel

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The total drift loss, with the pathwise charge bound from the
stopping rule. In particular its expectation does not require a new
integrability assumption. -/

def frame (l L : ℝ) := Ioc (l/2+L) (l-1)
def consume (j : ℝ → ℝ) (v : ℝ) := 1+j v

def loss (a C b l L T : ℝ) (j : ℝ → ℝ) (u : ℝ) :=
  translated (l/2) T (consume j) (windowKernel a C b L) u / price a b

lemma consumed_int {j : ℝ → ℝ} (hi : IntegrableOn j (Ioc s t)) :
    IntegrableOn (consume j) (Ioc s t) :=
  (integrableOn_const (by simp) (C := (1:ℝ))).add hi

lemma loss_nn {j : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hn : ∀ᵐ t ∂volume.restrict (Ioc (l/2) T), 0 ≤ j t) (L u) :
    0 ≤ loss a C b l L T j u :=
  div_nonneg (translated_nn (f := consume j)
    (hn.mono fun _ h => add_nonneg zero_le_one h)
    (fun t => (kernel_range ha hc (zero_lt_one.trans hb) L t).1) u) (price_pos hb _).le

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}
namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

lemma consumed : (∫ t in Ioc (l/2) T, consume j t) ≤ 20*l := by
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioc (l/2) T) := integrableOn_const (by simp)
  unfold consume
  rw [integral_add h₁ H.cost_int]
  have h₂ := unit_cap (show 0 ≤ l/2 by linarith [H.large]) H.horizon.1
  have h₃ := H.cost
  unfold acc at h₃
  linarith only [h₂,h₃,H.horizon.2]

theorem loss_bound (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b) (L) :
    Budget (volume.restrict (frame l L)) (loss a C b l L T j)
      (20*l * (∫ t in Ioc 0 L, survival a C b t) / price a b) := by
  have hb' := zero_lt_one.trans hb
  obtain ⟨hg,he⟩ := kernel_int ha hc hb' L
  obtain ⟨hi,hu⟩ := translated_total (consumed_int H.cost_int) hg (kernel_meas _ _ _ _)
  have hp := price_pos hb a
  have hn u := loss_nn ha hc hb H.cost_nn L u
  have hl : Integrable (loss a C b l L T j) := hi.div_const _
  have hf : 0 ≤ ∫ t in Ioc 0 L, survival a C b t :=
    integral_nonneg (fun _ => (exp_pos _).le)
  refine ⟨ae_of_all _ hn,hl.integrableOn,?_⟩
  refine (setIntegral_le_integral hl (ae_of_all _ hn)).trans ?_
  unfold loss
  rw [integral_div,hu,he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H.consumed hf) hp.le

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.consumed_int
#print axioms StableHeat.Growth.Sampling.loss_nn
#print axioms StableHeat.Growth.Sampling.WindowControl.consumed
#print axioms StableHeat.Growth.Sampling.WindowControl.loss_bound

