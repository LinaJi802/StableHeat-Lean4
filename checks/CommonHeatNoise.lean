import checks.BackwardStochasticTest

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
open SPDE.Dynkin

def pulse (a τ h x : ℝ) (u v : SPDE.Density Ω) : SPDE.Density Ω :=
  fun r w y => heatTest (Physical.lag τ h r) x y * (root a (u r w y) - root a (v r w y))

lemma pulse_predictable (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v)
    (a τ h x : ℝ) : SPDE.Predictable ℱ (pulse a τ h x u v) := by
  let _ := SPDE.pred ℱ
  have ht : Measurable[SPDE.pred ℱ] (Prod.fst : ℝ × Ω → ℝ) :=
    measurable_of_Ioi fun r => MeasurableSpace.measurableSet_generateFrom
      ⟨r,univ,MeasurableSet.univ,by ext; simp⟩
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ => heatTest (Physical.lag τ h p.1.1) x p.2) := by
    have hz : Measurable (fun p : (ℝ × Ω) × ℝ => p.1.1) := ht.comp measurable_fst
    unfold heatTest Physical.lag Heat.K
    fun_prop
  exact hm.mul ((Measurable.pow_const hu (1/a)).sub (Measurable.pow_const hv (1/a)))

omit m in
lemma pulse_field (a τ h x) (u v : SPDE.Density Ω) :
    let G := SPDE.reverse τ (Physical.tube h x)
    (fun w p => movingSource a u G 0 τ w p + -movingSource a v G 0 τ w p) =
      segmentField (linearField (pulse a τ h x u v)) 0 τ := by
  ext w p
  simp only [movingSource,segmentField,linearField,pulse,SPDE.reverse,Physical.tube,Physical.lag]
  split <;> ring

theorem pulse_noise (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    LocalIntegral N₀ 0 τ (segmentField (linearField (pulse a τ h x u v)) 0 τ)
      (fun w => M h x (X τ w)-M h x (Y τ w)) := by
  rw [← pulse_field]
  apply ((heat_noise hx ha hτ hh x).add (heat_noise hy ha hτ hh x).neg).congr
  exact ae_of_all _ fun w => by ring

end Details

end Manuscript

#print axioms Manuscript.Details.pulse_predictable
#print axioms Manuscript.Details.pulse_field
#print axioms Manuscript.Details.pulse_noise

