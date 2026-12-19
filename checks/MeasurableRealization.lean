import checks.IntegratedClosedEvent

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

variable {N : Noise a P ℱ} {X Y : SPDE.Path Ω} {u : SPDE.Density Ω}

lemma change_path (h : Paper.WeakSolution N μ X u)
    (hm : ∀ t ≥ 0, Measurable[ℱ t] (Y t))
    (he : ∀ᵐ w ∂P, ∀ t ≥ 0, Y t w = X t w) : Paper.WeakSolution N μ Y u := by
  refine ⟨⟨hm,?_,?_,h.nonneg,h.predictable,?_⟩,?_⟩
  · filter_upwards [h.cadlag,he] with w hw hy
    have hh : (fun t => Y (max t 0) w) = fun t => X (max t 0) w :=
      funext fun _ => hy _ (le_max_right ..)
    rwa [hh]
  · filter_upwards [h.initial,he] with w hw hy
    exact (hy _ le_rfl).trans hw
  · filter_upwards [h.represents,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hz hy ht
    rwa [hy _ (le_of_lt ht)]
  intro φ hφ
  obtain ⟨I,hi,hu⟩ := h.equation φ hφ
  refine ⟨I,hi,?_⟩
  filter_upwards [hu,he] with w hw hy t ht
  rw [hy t ht,hw t ht]
  congr 3
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [hy r hr.1.le]

theorem joint_version (h : Paper.WeakSolution N μ X u) :
    ∃ Y, Paper.WeakSolution N μ Y u ∧ Measurable (fun z : Ω × ℝ => Y z.2 z.1) := by
  classical
  obtain ⟨A,ha,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h.cadlag)
  let Y : SPDE.Path Ω := fun t w => if w ∈ A then μ else X (max t 0) w
  have hv : ∀ t ≥ 0, Measurable[ℱ t] (Y t) := by
    intro t ht
    unfold Y
    rw [max_eq_left ht]
    exact Measurable.ite (N.complete.measurableSet_of_null h₀ t) measurable_const (h.adapted t ht)
  have he : ∀ᵐ w ∂P, ∀ t ≥ 0, Y t w = X t w := by
    filter_upwards [ae_iff.mpr (show P {w | ¬ w ∉ A} = 0 by simpa)] with w hw t ht
    simp only [Y,ite_eq_right hw,max_eq_left ht]
  refine ⟨Y,change_path h hv he,joint_right (X := Y) ?_ ?_⟩
  · intro t
    exact Measurable.ite hm measurable_const ((h.adapted _ (le_max_right t 0)).mono (ℱ.le _) le_rfl)
  intro w
  by_cases hw : w ∈ A
  · simp only [Y,ite_eq_left hw]
    exact continuous_const.isCadlag.isRightContinuous
  simp only [Y,ite_eq_right hw]
  exact (not_not.mp (mt (@ha w) hw)).isRightContinuous

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.change_path
#print axioms Manuscript.Mesh.Coupled.joint_version

