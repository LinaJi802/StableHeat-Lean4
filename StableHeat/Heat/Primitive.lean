import StableHeat.Heat.Ode

/-! Equivalent formulation of transported trajectories by integral increments.
This allows changes of variables without differentiating a weak solution. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology
variable {s r t : ℝ} {u v F G : SpaceTime}

namespace Trajectory

lemma back_integrable (h : Trajectory u F) (hs : 0 < s) (hst : s ≤ t) (x) :
    IntervalIntegrable (back F t x) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
  have hi := (h.ac hs hst x).intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst] at hi
  exact hi.congr ((h.diff hs hst x).mono fun _ hx => hx.deriv)

lemma increment (h : Trajectory u F) (hs : 0 < s) (hr : r ∈ Icc s t) (x) :
    (∫ i in s..r, back F t x i) = back u t x r - back u t x s := by
  have ht := hr.1.trans hr.2
  have hi := (h.ac hs ht x).mono (uIcc_subset_uIcc_left (mem_uIcc_of_le hr.1 hr.2))
  rw [← hi.integral_deriv_eq_sub,intervalIntegral.integral_of_le hr.1,
    intervalIntegral.integral_of_le hr.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right hr.2) (h.diff hs ht x)).mono fun _ hx => hx.deriv.symm

theorem of_primitive (h : Strip u) (hb : ∀ t > 0, BB (F t))
    (hi : ∀ {s t}, 0 < s → s ≤ t → ∀ x, IntervalIntegrable (back F t x) volume s t)
    (he : ∀ {s r t}, 0 < s → r ∈ Icc s t → ∀ x,
      (∫ i in s..r, back F t x i) = back u t x r - back u t x s) : Trajectory u F := by
  refine ⟨h,hb,?_,?_⟩
  · intro s t hs ht x
    have hc : AbsolutelyContinuousOnInterval (fun _ => back u t x s) s t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    apply (((hi hs ht x).absolutelyContinuousOnInterval_intervalIntegral
      (c := s) (by simp)).add hc).congr
    rw [uIcc_of_le ht]
    exact fun r hr => by simp only [Pi.add_apply,he hs hr x,sub_add_cancel]
  · intro s t hs ht x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hi hs ht x).ae_hasDerivAt_integral] with r hr hd
    apply ((hd (mem_uIcc_of_le hr.1.le hr.2.le) s (by simp)).add_const
      (back u t x s)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + back u t x s)
      (he hs (Ioo_subset_Icc_self hz) _).symm)

lemma add (h : Trajectory u F) (k : Trajectory v G) :
    Trajectory (fun t x => u t x + v t x) (fun t x => F t x + G t x) := by
  refine ⟨⟨fun _ hr => (h.bb _ hr).add (k.bb _ hr),?_⟩,fun _ hr =>
    (h.source _ hr).add (k.source _ hr),?_,?_⟩
  · intro s T hs hst
    obtain ⟨C,hC,hc⟩ := h.bound s T hs hst
    obtain ⟨D,hD,hd⟩ := k.bound s T hs hst
    exact ⟨C+D,add_nonneg hC hD,fun r hr y =>
      (abs_add_le _ _).trans (add_le_add (hc _ hr _) (hd _ hr _))⟩
  · intro s t hs hst x
    apply ((h.ac hs hst x).add (k.ac hs hst x)).congr
    rw [uIcc_of_le hst]
    intro r hr
    have hp := hs.trans_le hr.1
    exact (P_add (h.bb r hp) (k.bb r hp) _ _).symm
  · intro s t hs hst x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h.diff hs hst x,k.diff hs hst x]
      with r hr h₁ h₂
    have hp := hs.trans hr.1
    apply ((h₁.add h₂).congr_of_eventuallyEq ?_).congr_deriv
    · exact (P_add (h.source _ hp) (k.source _ hp) _ _).symm
    · filter_upwards [lt_mem_nhds hp] with z hz
      exact P_add (h.bb z hz) (k.bb z hz) _ _

end Trajectory
end StableHeat.Heat
