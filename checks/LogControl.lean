import checks.WindowControl

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The second integral starts at τ₀, including the case of a stop
strictly before τ₀. -/

def occupation (Y L j : ℝ → ℝ) (s : ℝ) := 1 + Y s + L s + j s

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}
namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

lemma log_bound (ht : t ∈ Icc 0 T) (hd : IntegrableOn dL (Ioc (l/2) t)) :
    IntegrableOn L' (Ioc (l/2) t) ∧
    acc l t L' ≤ 4 * (L' (l/2) + k*(20*l) + fluctuation (l/2) t L' dL) := by
  have hs : Ioc (l/2) t ⊆ Ioc (l/2) T := Ioc_subset_Ioc_right ht.2
  have hi := H.log_meas.mono_measure (Measure.restrict_mono hs le_rfl)
  have hh := H.log_drop.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hl : 0 ≤ l/2 := by linarith [H.large]
  have hn : ∀ᵐ v ∂volume.restrict (Ioc (l/2) t), 0 ≤ L' v :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hv =>
      H.log_nn _ ⟨hl.trans hv.1.le,hv.2.trans (ht.2.trans (le_max_right _ _))⟩
  obtain ⟨hj,hc⟩ := H.cost_bound ht
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioc (l/2) t) := integrableOn_const (by simp)
  have h₂ := (h₁.add hj).const_mul k
  have h₃ := H.log_nn (max (l/2) t) ⟨hl.trans (le_max_left _ _),max_le_max le_rfl ht.2⟩
  obtain ⟨hy,hu⟩ := dissipation (B := fun s => k*(1+j s)) (by norm_num : (0:ℝ) < 1/4)
    hi h₂ hd (hn.and hh) h₃
  rw [integral_const_mul,integral_add h₁ hj] at hu
  have h₄ := unit_cap hl ht.1
  have h₅ := mul_le_mul_of_nonneg_left
    (show (∫ _ in Ioc (l/2) t, (1:ℝ)) + (∫ v in Ioc (l/2) t, j v) ≤ 20*l by
      unfold acc at hc; linarith only [h₄,hc,ht.2,H.horizon.2]) H.log
  exact ⟨hy,by unfold acc; linarith only [hu,h₅]⟩

lemma positive (ht : t ∈ Icc 0 T) :
    ∀ᵐ v ∂volume.restrict (Ioc (l/2) t), 1 ≤ occupation Y L' j v := by
  have hs : Ioc (l/2) t ⊆ Ioc (l/2) T := Ioc_subset_Ioc_right ht.2
  filter_upwards [H.cost_nn.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
    ae_restrict_mem measurableSet_Ioc] with v hv hu
  have hp : v ∈ Icc (0:ℝ) T := ⟨by linarith [H.large,hu.1],hu.2.trans ht.2⟩
  have hl := H.log_nn v ⟨hp.1,hp.2.trans (le_max_right _ _)⟩
  unfold occupation
  linarith only [hl,hv,H.old_nn v hp]

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.WindowControl.log_bound
#print axioms StableHeat.Growth.Sampling.WindowControl.positive

