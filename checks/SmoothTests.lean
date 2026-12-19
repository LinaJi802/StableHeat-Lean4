import checks.ClosedMovingSource

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}

lemma compact_source (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hf : SPDE.Test φ) :
    LocalIntegral N₀ s t (Joint.source a u φ s t) (Joint.output X φ s t) := by
  have h : Paper.FromZeroTo N₀ X u φ t := fun z hz _ => Paper.from_localization hx ha hf z hz
  exact h.increment hf hx.cadlag hs ht le_rfl

theorem smooth_test (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hf : SPDE.Smooth φ) :
    LocalIntegral N₀ s t (Joint.source a u φ s t) (Joint.output X φ s t) := by
  let g := fun k : ℕ => cutoff ((k:ℝ)+1)*φ
  have h₁ (k) : SPDE.Test (g k) := by
    have e := cutoff_test (R := (k:ℝ)+1) (by positivity)
    exact ⟨e.1.mul hf.smooth,e.2.mul_right⟩
  obtain ⟨B,_,hb⟩ := hf.localization
  have h₃ (k y) : |g k y| ≤ B := (hb k y).1
  have h₄ (k y) : |lap (g k) y| ≤ B := (hb k y).2
  have h₅ (y) : Tendsto (fun k => g k y) atTop (𝓝 (φ y)) :=
    tendsto_const_nhds.congr' ((hf.localized y).mono fun _ he => he.1.symm)
  have h₆ (y) : Tendsto (fun k => lap (g k) y) atTop (𝓝 (lap φ y)) :=
    tendsto_const_nhds.congr' ((hf.localized y).mono fun _ he => he.2.symm)
  refine moving_closed hx ha hs ht (f := fun _ => φ) (F := fun k _ => g k)
    (X' := fun k => Joint.output X (g k) s t)
    (fun k => compact_source hx ha hs ht (h₁ k)) (fun k _ _ => h₃ k) (fun _ _ => h₅) ?_
  filter_upwards [hx.cadlag] with w hw
  have he (η : State) := eval_limit η (fun k => (h₁ k).meas) h₃ h₅
  have hl := along_limit hw hs t (fun k => (h₁ k).smooth.lap_cont) h₄ h₆
  exact ((he (X t w)).sub (he (X s w))).sub (hl.const_mul (1/2:ℝ))

end Details

end Manuscript

#print axioms Manuscript.Details.compact_source
#print axioms Manuscript.Details.smooth_test

