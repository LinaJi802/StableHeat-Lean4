import checks.OptionalLimit

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable {D : ℝ → Ω → ℝ}

namespace Endpoint
variable (J : Endpoint P ℱ D)
include J

variable [ℱ.IsComplete P]

lemma cap_meas (G : Bounded ℱ τ) (hr : 0 ≤ r) :
    Measurable[ℱ r] (fun w => D (min (τ w) r) w) := by
  let Y (n : ℕ) := P[D 1 | ((G.rounded n).cap hr).stop.measurableSpace]
  have hm (n : ℕ) : Measurable[ℱ r] (Y n) :=
    stronglyMeasurable_condExp.measurable.mono
      (((G.rounded n).cap hr).stop.measurableSpace_le_of_le_const
        fun w => WithTop.coe_le_coe.mpr (min_le_right ..)) le_rfl
  intro B hB
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (Measurable.limsup hm hB) ?_
  filter_upwards [J.cap_projects G hr] with w hw
  simp only [Y,mem_preimage,hw.limsup_eq]

lemma stopped_meas (G : Bounded ℱ τ) :
    Measurable[G.stop.measurableSpace] (fun w => D (τ w) w) := by
  intro B hB
  refine ⟨?_,fun t => ?_⟩
  · have he : (fun w => D (τ w) w) = fun w => D (min (τ w) 1) w :=
      funext fun w => by rw [min_eq_left (G.mem w).2]
    rw [he]
    exact le_iSup (fun i => ℱ i) (1:ℝ) _ (J.cap_meas G zero_le_one hB)
  rcases le_or_gt 0 t with ht|ht
  · apply ((J.cap_meas G ht hB).inter (G.stop t)).congr
    ext w
    simp only [mem_inter_iff,mem_preimage,Set.mem_ofPred_eq,WithTop.coe_le_coe]
    exact and_congr_left_iff.mpr fun h => by rw [min_eq_left h]
  have he : {w | (τ w : WithTop ℝ) ≤ ↑t} = ∅ := by
    ext w
    simp [(ht.trans_le (G.mem w).1).not_ge]
  rw [he]
  simp

theorem optional (G : Bounded ℱ τ) :
    (fun w => D (τ w) w) =ᵐ[P] P[D 1 | G.stop.measurableSpace] :=
  ae_eq_condExp_of_forall_setIntegral_eq G.stop.measurableSpace_le J.int
    (fun _ _ _ => (J.stopped_int G).integrableOn) (fun _ hA _ => J.mean_event G hA)
    (J.stopped_meas G).aestronglyMeasurable

end Endpoint

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.Endpoint.cap_meas
#print axioms StableHeat.Growth.SourceStop.Endpoint.stopped_meas
#print axioms StableHeat.Growth.SourceStop.Endpoint.optional

