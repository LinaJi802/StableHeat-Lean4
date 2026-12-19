import checks.LocalizedBudget

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

lemma gated_left (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n)
    (hs : 0 < s) :
    gatedTotal a d μ n s =
      ∫⁻ ω, ENNReal.ofReal (stoppedPreMass a d μ n ω s) ∂base a := by
  have hm : Measurable (uncurry fun y ω => gateLimit a d μ n ω s y) :=
    (gateLimit_Borel a d μ n).comp measurable_snd measurable_const measurable_fst
  rw [gatedTotal,lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [full_total ha hd μ hs,wipe_ae a s] with ω he hw
  by_cases h : (s:WithTop ℝ) ≤ liveStop a d μ n ω
  · simp only [gateLimit,stoppedPreMass,h,ite_true,hw]
    exact he
  · simp only [gateLimit,stoppedPreMass,h,ite_false,lintegral_zero,ENNReal.ofReal_zero]

def exposed (a d T : ℝ) (μ : SPDE.State) (n : ℕ) :=
  ∫⁻ ω, ∫⁻ s in Ioc (0:ℝ) T, ENNReal.ofReal (stoppedPreMass a d μ n ω s) ∂volume ∂base a

theorem exposed_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T n) :
    exposed a d T μ n = ∫⁻ s in Ioc (0:ℝ) T, gatedTotal a d μ n s := by
  rw [exposed,lintegral_lintegral_swap
    (stoppedPreMass_meas a d μ n).ennreal_ofReal.aemeasurable]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs =>
    (gated_left ha hd μ n hs.1).symm)

theorem exposed_cap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T n) :
    exposed a d T μ n ≤ ENNReal.ofReal (mass μ) * ENNReal.ofReal T := by
  rw [exposed_eq ha hd]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (mass μ)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [gated_left ha hd μ n ht.1]
    exact (preMass_budget ha hd μ n (⟨t,ht.1.le⟩ : ℝ≥0)).cap
  · rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.gated_left
#print axioms Manuscript.Details.exposed_eq
#print axioms Manuscript.Details.exposed_cap

