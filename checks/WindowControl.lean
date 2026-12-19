import checks.DissipativeDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A pathwise form of the two stopped estimates in (4.13).
Y is read from zero and log Π from l/2. The cost j is dominated by
the accumulated boundary rate U+j. -/
variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}

structure WindowControl (l T c K k : ℝ) (Y L' j dY dL : ℝ → ℝ) : Prop where
  large : 0 ≤ l
  horizon : T ∈ Icc 0 (2*l)
  force : 0 < c
  old : 0 ≤ K
  log : 0 ≤ k
  old_meas : AEStronglyMeasurable Y (volume.restrict (Ioc 0 T))
  old_nn : ∀ v ∈ Icc 0 T, 0 ≤ Y v
  old_drop : ∀ᵐ v ∂volume.restrict (Ioc 0 T), dY v ≤ K - c*Y v
  log_meas : AEStronglyMeasurable L' (volume.restrict (Ioc (l/2) T))
  log_nn : ∀ v ∈ Icc 0 (max (l/2) T), 0 ≤ L' v
  log_drop : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), dL v ≤ k*(1+j v) - 1/4*L' v
  cost_int : IntegrableOn j (Ioc (l/2) T)
  cost_nn : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), 0 ≤ j v
  cost : acc l T j ≤ 18*l

namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

lemma old_bound (ht : t ∈ Icc 0 T) (hd : IntegrableOn dY (Ioc 0 t)) :
    IntegrableOn Y (Ioc (l/2) t) ∧
    acc l t Y ≤ c⁻¹ * (Y 0 + K*(2*l) + fluctuation 0 t Y dY) := by
  have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hb : Ioc (l/2) t ⊆ Ioc 0 t := Ioc_subset_Ioc_left (by linarith [H.large])
  have hi := H.old_meas.mono_measure (Measure.restrict_mono hs le_rfl)
  have hh := H.old_drop.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hn : ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) t), 0 ≤ Y v :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hv =>
      H.old_nn _ ⟨hv.1.le,hv.2.trans ht.2⟩
  obtain ⟨hy,hu⟩ := dissipation (B := fun _ => K) H.force hi
    (integrableOn_const (by simp)) hd (hn.and hh)
    (by rw [max_eq_right ht.1]; exact H.old_nn _ ht)
  have h₁ := (time_cap le_rfl ht.1 H.old).trans
    (mul_le_mul_of_nonneg_left (ht.2.trans H.horizon.2) H.old)
  have h₂ : acc l t Y ≤ ∫ v in Ioc (0:ℝ) t, Y v :=
    setIntegral_mono_set hy hn (Eventually.of_forall fun _ hv => hb hv)
  exact ⟨hy.mono_set hb,(le_inv_mul_iff₀ H.force).mpr
    ((mul_le_mul_of_nonneg_left h₂ H.force.le).trans
      (hu.trans (add_le_add (add_le_add le_rfl h₁) le_rfl)))⟩

lemma cost_bound (ht : t ∈ Icc 0 T) :
    IntegrableOn j (Ioc (l/2) t) ∧ acc l t j ≤ 18*l :=
  ⟨H.cost_int.mono_set (Ioc_subset_Ioc_right ht.2),
    (setIntegral_mono_set H.cost_int H.cost_nn
      (Eventually.of_forall fun v (hv : v ∈ Ioc (l/2) t) =>
        Ioc_subset_Ioc_right ht.2 hv)).trans H.cost⟩

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.WindowControl.old_bound
#print axioms StableHeat.Growth.Sampling.WindowControl.cost_bound

