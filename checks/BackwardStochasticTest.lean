import checks.TimeTests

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

lemma mollified_noise (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Dynkin.Flow f Ito.zero) (hs : 0 ≤ s) (ht : s ≤ t) (n : ℕ) :
    LocalIntegral N₀ s t (movingSource a u (smear t f n) s t)
      (fun w => SPDE.eval (X t w) (smear t f n t) - SPDE.eval (X s w) (smear t f n s)) := by
  apply (curve_test hx ha (hf.smooth t n) hs ht le_rfl).congr
  refine ae_of_all _ fun w => movingI_zero ht ?_
  intro r
  ext y
  simp [smear,SPDE.reverse,forcing,smoothen,mollify,Ito.zero,Lap]

theorem backward_noise (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Dynkin.Flow f Ito.zero) (hs : 0 ≤ s) (ht : s ≤ t) :
    LocalIntegral N₀ s t (movingSource a u (SPDE.reverse t f) s t)
      (fun w => SPDE.eval (X t w) (SPDE.reverse t f t) - SPDE.eval (X s w) (SPDE.reverse t f s)) := by
  obtain ⟨B,hB⟩ := smear_approx t hf.base
  refine moving_closed hx ha hs ht (B := B) (F := smear t f)
    (X' := fun n w => SPDE.eval (X t w) (smear t f n t) - SPDE.eval (X s w) (smear t f n s))
    (mollified_noise hx ha hf hs ht) (fun n r _ => ((hB r).bound n).norm)
    (fun r _ => (hB r).limit) ?_
  exact ae_of_all _ fun w => ((hB t).eval (X t w)).sub ((hB s).eval (X s w))

theorem heat_noise (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    LocalIntegral N₀ 0 τ (movingSource a u (SPDE.reverse τ (Physical.tube h x)) 0 τ)
      (fun w => M h x (X τ w)-M (τ+h) x μ) := by
  apply (backward_noise hx ha (Physical.tube_flow hh x) le_rfl hτ).congr
  filter_upwards [hx.initial] with w hw
  simp only [SPDE.reverse,Physical.tube,hw,sub_self,sub_zero,max_self,zero_add,max_eq_left hτ,M]

end Details

end Manuscript

#print axioms Manuscript.Details.mollified_noise
#print axioms Manuscript.Details.backward_noise
#print axioms Manuscript.Details.heat_noise

