import checks.HistoryProjection

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

lemma good_past_eq {v : Timeline 1} (hT : 0 ≤ T) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 T)) (hh : T + r ≤ h)
    (he : ⇑v =ᵐ[spanTime 1] (Iic h).indicator ⇑u) :
    v ∈ good T r f ↔ u ∈ good T r f := by
  rw [good_iff hT hr hf,good_iff hT hr hf]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hw : window v s (s+r) = window u s (s+r) := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [he] with t ht hst
    exact ht.trans (indicator_of_mem (show t ∈ Iic h from
      hst.2.trans ((add_le_add_left hs.2 _).trans hh)) _)
  rw [avg,avg,hw]

theorem good_past (hu : Predictable ℱ U) (hv : Predictable ℱ V)
    (hi : ∀ᵐ w ∂P, Integrable (panel U w) (strip 1))
    (hj : ∀ᵐ w ∂P, Integrable (panel V w) (strip 1))
    (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T)) (hh : T + r ≤ h) :
    ∃ E, MeasurableSet[ℱ h] E ∧ E =ᵐ[P] diffTotal U V ⁻¹' good T r f := by
  refine ⟨history U V h ⁻¹' good T r f,
    (good_open hT hr hf).measurableSet.preimage (history_meas hu hv h),?_⟩
  filter_upwards [hi,hj] with w hw hw'
  exact good_past_eq hT hr hf hh (history_coe hw hw' h)

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.good_past_eq
#print axioms StableHeat.Cut.WindowLimit.good_past

