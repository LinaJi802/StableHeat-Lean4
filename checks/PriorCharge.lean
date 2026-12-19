import checks.WindowLossSlice

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The cost of missing the initial event Aᵤ. It suffices to translate
the stopped nonnegative old-mass and logarithmic observations.
The truncations at zero only affect off-support values. -/

def atRisk (Y L' : ℝ → ℝ) (t : ℝ) := max 0 (Y t) + max 0 (L' t)

def prior (l L T : ℝ) (Y L' : ℝ → ℝ) (u : ℝ) :=
  (Ioc (l/2) T).indicator (atRisk Y L') (u-L)

def earlyFlag (l T : ℝ) : ℝ := if T < l-1 then 1 else 0

def gate (L T R : ℝ) (Y L' : ℝ → ℝ) (u : ℝ) : Prop :=
  u-L < T ∧ Y (u-L) ≤ R ∧ L' (u-L) ≤ R

lemma flag_range (l T) : earlyFlag l T ∈ Icc 0 1 := by
  unfold earlyFlag; split <;> constructor <;> norm_num

lemma prior_nn (l L T Y L' u) : 0 ≤ prior l L T Y L' u :=
  indicator_nonneg (fun _ _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) _

lemma missed {Y L' : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (l/2+L) (l-1))
    (hl : 0 ≤ L) (hR : 0 < R) (hm : ¬ gate L T R Y L' u) :
    1 ≤ earlyFlag l T + prior l L T Y L' u / R := by
  by_cases he : T < l-1
  · rw [earlyFlag,ite_eq_left he]
    exact le_add_of_nonneg_right (div_nonneg (prior_nn _ _ _ _ _ _) hR.le)
  have ht : u-L < T := by linarith [hu.2]
  have hv : u-L ∈ Ioc (l/2) T := ⟨by linarith [hu.1],ht.le⟩
  rw [earlyFlag,ite_eq_right he,zero_add,one_le_div hR,prior,indicator_of_mem hv,atRisk]
  by_cases hy : Y (u-L) ≤ R
  · have h₁ : R < L' (u-L) := lt_of_not_ge fun h => hm ⟨ht,hy,h⟩
    exact h₁.le.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))
  exact (lt_of_not_ge hy).le.trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right (le_max_left _ _)))

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}
namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

lemma prior_budget (hi : IntegrableOn (occupation Y L' j) (Ioc (l/2) T)) (L) :
    Budget (volume.restrict (frame l L)) (prior l L T Y L') (acc l T (occupation Y L' j)) := by
  have hs : Ioc (l/2) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left (by linarith [H.large])
  have hy := H.old_meas.mono_measure (Measure.restrict_mono hs le_rfl)
  have hm : AEStronglyMeasurable (atRisk Y L') (volume.restrict (Ioc (l/2) T)) :=
    ((aemeasurable_const.max hy.aemeasurable).add
      (aemeasurable_const.max H.log_meas.aemeasurable)).aestronglyMeasurable
  have hn : ∀ᵐ t ∂volume.restrict (Ioc (l/2) T), atRisk Y L' t ∈ Icc 0 (occupation Y L' j t) := by
    filter_upwards [H.cost_nn,ae_restrict_mem measurableSet_Ioc] with t ht hv
    have hp := Ioc_subset_Icc_self (hs hv)
    have h₁ := H.old_nn t hp
    have h₂ := H.log_nn t (Icc_subset_Icc_right (le_max_right _ _) hp)
    rw [atRisk,max_eq_right h₁,max_eq_right h₂,occupation]
    constructor <;> linarith
  have hr : IntegrableOn (atRisk Y L') (Ioc (l/2) T) :=
    hi.mono' hm (hn.mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2)
  have hf : Integrable (prior l L T Y L') :=
    (hr.integrable_indicator measurableSet_Ioc).comp_sub_right L
  have hx := ae_of_all (volume : Measure ℝ) (prior_nn l L T Y L')
  refine ⟨ae_of_all _ (prior_nn _ _ _ _ _),hf.integrableOn,
    (setIntegral_le_integral hf hx).trans ?_⟩
  unfold prior
  rw [integral_sub_right_eq_self,integral_indicator measurableSet_Ioc]
  exact integral_mono_ae hr hi (hn.mono fun _ h => h.2)

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.missed
#print axioms StableHeat.Growth.Sampling.WindowControl.prior_budget

