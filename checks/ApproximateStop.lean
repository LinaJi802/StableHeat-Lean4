import checks.CountableOptional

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

omit [IsProbabilityMeasure P] in
lemma values_tend (G : Bounded ℱ τ) :
    ∀ᵐ w ∂P, ∀ r ≥ 0,
      Tendsto (fun n => D (min (tick n (τ w)) r) w) atTop (𝓝 (D (min (τ w) r) w)) := by
  filter_upwards [J.right] with w h r hr
  have h₀ := (G.mem w).1
  have hq : Tendsto (fun n => min (tick n (τ w)) r) atTop (𝓝[≥] (min (τ w) r)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_nhdsWithin_iff.mp (tick_tendsto h₀)).1.min tendsto_const_nhds,
        Eventually.of_forall fun _ => min_le_min_right r (tick_ge ..)⟩
  have hl := (continuousWithinAt_Ioi_iff_Ici.mp (h (min (τ w) r))).tendsto.comp hq
  rw [max_eq_left (le_min h₀ hr)] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply,max_eq_left (le_min (h₀.trans (tick_ge ..)) hr)]

lemma cap_projects (G : Bounded ℱ τ) (hr : 0 ≤ r) :
    ∀ᵐ w ∂P, Tendsto
      (fun n => P[D 1 | ((G.rounded n).cap hr).stop.measurableSpace] w)
        atTop (𝓝 (D (min (τ w) r) w)) := by
  have he : ∀ᵐ w ∂P, ∀ n : ℕ, D (min (tick n (τ w)) r) w =
      P[D 1 | ((G.rounded n).cap hr).stop.measurableSpace] w := by
    apply ae_all_iff.mpr
    intro n
    apply J.countable_stop ((G.rounded n).cap hr)
    refine ((tick_range (τ := τ) n).image (fun q => min q r)).mono ?_
    rintro _ ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  filter_upwards [J.values_tend G,he] with w h e
  exact (h r hr).congr' (Eventually.of_forall e)

lemma projects (G : Bounded ℱ τ) :
    ∀ᵐ w ∂P, Tendsto (fun n => P[D 1 | (G.rounded n).stop.measurableSpace] w)
      atTop (𝓝 (D (τ w) w)) := by
  have he : ∀ᵐ w ∂P, ∀ n : ℕ, D (tick n (τ w)) w =
      P[D 1 | (G.rounded n).stop.measurableSpace] w :=
    ae_all_iff.mpr fun n => J.countable_stop (G.rounded n) (tick_range n)
  filter_upwards [J.values_tend G,he] with w h e
  have hi := h 1 zero_le_one
  rw [min_eq_left (G.mem w).2] at hi
  refine hi.congr' (Eventually.of_forall fun n => ?_)
  rw [min_eq_left (tick_le n (G.mem w).2),e n]

end Endpoint

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.Endpoint.cap_projects
#print axioms StableHeat.Growth.SourceStop.Endpoint.projects

