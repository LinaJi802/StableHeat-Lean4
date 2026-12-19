import checks.StoppedFatou

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Integrating a dissipative drift up to a possibly earlier stopping
time. Empty intervals have zero cost and zero increment. -/
variable {B M U : ℝ → ℝ}

def fluctuation (s t : ℝ) (f g : ℝ → ℝ) :=
  f (max s t) - f s - ∫ v in Ioc s t, g v

lemma dissipation (hc : 0 < c) (hm : AEStronglyMeasurable f (volume.restrict (Ioc s t)))
    (hb : IntegrableOn B (Ioc s t)) (hg : IntegrableOn g (Ioc s t))
    (hp : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ f v ∧ g v ≤ B v - c*f v)
    (ht : 0 ≤ f (max s t)) :
    IntegrableOn f (Ioc s t) ∧
    c * (∫ v in Ioc s t, f v) ≤ f s + (∫ v in Ioc s t, B v) + fluctuation s t f g := by
  have hl : IntegrableOn f (Ioc s t) := by
    refine ((hb.sub hg).div_const c).mono' hm ?_
    filter_upwards [hp] with v hv
    rw [Real.norm_of_nonneg hv.1,le_div_iff₀ hc,Pi.sub_apply]
    linarith only [hv.2]
  have he := integral_mono_ae hg (hb.sub (hl.const_mul c)) (hp.mono fun _ h => h.2)
  rw [integral_sub' hb (hl.const_mul c),integral_const_mul] at he
  exact ⟨hl,by unfold fluctuation; linarith only [ht,he]⟩

lemma time_cap (hs : 0 ≤ s) (ht : 0 ≤ t) (hK : 0 ≤ C) :
    (∫ _ in Ioc s t, C) ≤ C*t := by
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) ht) hK

lemma unit_cap (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ _ in Ioc s t, (1:ℝ)) ≤ t := by
  simpa only [one_mul] using time_cap hs ht zero_le_one

lemma partial_cost (ht : t ≤ T) (hm : AEStronglyMeasurable f (volume.restrict (Ioc s T)))
    (hi : IntegrableOn g (Ioc s T))
    (h : ∀ᵐ v ∂volume.restrict (Ioc s T), f v ∈ Icc 0 (g v)) :
    IntegrableOn f (Ioc s t) ∧ (∫ v in Ioc s t, f v) ≤ ∫ v in Ioc s T, g v := by
  have hl : IntegrableOn f (Ioc s T) :=
    hi.mono' hm (h.mono fun _ hv => (Real.norm_of_nonneg hv.1).le.trans hv.2)
  exact ⟨hl.mono_set (Ioc_subset_Ioc_right ht),
    (setIntegral_mono_set hl (h.mono fun _ hv => hv.1)
      (Eventually.of_forall fun v (hv : v ∈ Ioc s t) => Ioc_subset_Ioc_right ht hv)).trans
      (integral_mono_ae hl hi (h.mono fun _ hv => hv.2))⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.dissipation
#print axioms StableHeat.Growth.Sampling.time_cap
#print axioms StableHeat.Growth.Sampling.partial_cost

