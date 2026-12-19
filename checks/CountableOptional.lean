import checks.TickStopping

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


/-- A closed martingale on [0,1], right continuous outside a single null set. -/
structure Endpoint (P : Measure Ω) (ℱ : Filtration ℝ m) (D : ℝ → Ω → ℝ) : Prop where
  int : Integrable (D 1) P
  project : ∀ t ∈ Icc (0:ℝ) 1, P[D 1 | ℱ t] =ᵐ[P] D t
  right : ∀ᵐ w ∂P, IsRightContinuous (fun t => D (max t 0) w)

lemma endpoint (W : Share H m₀) : Endpoint P ℱ (capital X Y) := by
  have he : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨H.cap_int he,fun t ht =>
    W.horizon.forward.condExp_ae_eq (i := ⟨t,ht⟩) (j := ⟨1,he⟩) ht.2,?_⟩
  filter_upwards [H.high.cadlag,H.low.cadlag] with w hx hy
  exact capital_right hx hy

namespace Endpoint
variable (J : Endpoint P ℱ D)
include J

lemma countable_stop (G : Bounded ℱ τ) (hc : (range τ).Countable) :
    (fun w => D (τ w) w) =ᵐ[P] P[D 1 | G.stop.measurableSpace] := by
  have hp : ∀ᵐ w ∂P, ∀ q ∈ range τ, P[D 1 | ℱ q] w = D q w := by
    apply (ae_ball_iff hc).mpr
    rintro q ⟨w,rfl⟩
    exact J.project _ (G.mem w)
  have hr : (range (fun w => (τ w : WithTop ℝ))).Countable :=
    (hc.image (fun t => (t : WithTop ℝ))).mono (by rintro _ ⟨w,rfl⟩; exact ⟨_,⟨w,rfl⟩,rfl⟩)
  have hh := (martingale_condExp (D 1) ℱ P).stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    G.stop (fun w => WithTop.coe_le_coe.mpr (G.mem w).2) hr
  refine EventuallyEq.trans ?_ (hh.trans (condExp_congr_ae (J.project _ ⟨zero_le_one,le_rfl⟩)))
  filter_upwards [hp] with w h
  exact (h (τ w) ⟨w,rfl⟩).symm

end Endpoint

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.endpoint
#print axioms StableHeat.Growth.SourceStop.Endpoint.countable_stop

