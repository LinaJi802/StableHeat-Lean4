import checks.NormalizedWeight

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
open Bands Jump.Tune

def dampingFloor (a : ℝ) := exp (-(2*price a/(3-a)))
lemma dampingFloor_pos (a : ℝ) : 0 < dampingFloor a := exp_pos _

lemma damping_range (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (hH : 0 < H) :
    ∀ r ∈ Icc (0:ℝ) H, Balance.factor ((atH a hL H).k a) r ∈ Icc (dampingFloor a) 1 := by
  intro r hr
  let q := atH a hL H
  have hi : IntegrableOn (q.k a) (Ioc 0 H) := (heatPow_int ha hH.le).const_mul _
  obtain ⟨h₁,h₂⟩ := exact_k ha hH hL
  have ht : (∫ r in Ioc 0 H, q.k a r) = 2*price a/(3-a) := h₁.trans h₂
  refine ⟨exp_le_exp.mpr (neg_le_neg ?_),Balance.factor_le (fun t ht => (q.k_pos _ ht).le) r⟩
  rw [← ht]
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioc).mono fun _ hh =>
    (q.k_pos _ hh.1).le) (Eventually.of_forall (Ioc_subset_Ioc_right hr.2))

lemma damping_ac (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) :
    ContinuousOn (Balance.factor (q.k a)) (uIcc 0 H) :=
  (Balance.factor_scalar hH (fun _ hr => (q.k_pos a hr).le)
    ((heatPow_int ha hH.le).const_mul _)).ac.continuousOn

lemma damping_int (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) :
    IntegrableOn (Balance.factor (q.k a)) (Ioc 0 H) :=
  by
    have h := damping_ac q ha hH
    rw [uIcc_of_le hH.le] at h
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma damping_mul (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H)
    {G : ℝ → ℝ} (hg : IntegrableOn G (Ioc 0 H)) :
    IntegrableOn (fun r => Balance.factor (q.k a) r * G r) (Ioc 0 H) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mpr hg).continuousOn_mul
      (damping_ac q ha hH))

end Details

end Manuscript

#print axioms Manuscript.Details.dampingFloor_pos
#print axioms Manuscript.Details.damping_range
#print axioms Manuscript.Details.damping_ac
#print axioms Manuscript.Details.damping_int
#print axioms Manuscript.Details.damping_mul

