import checks.BackwardLaplaceLaw
import checks.UniformResponse

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem laplace_from_process (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Data φ) (hc : Continuous φ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, transform φ (X t w) ∂P) =
      ∫ w in A, transform (functionV a φ (t-s)) (X s w) ∂P := by
  have ht := hs.trans hst
  have hm := (backward_laplace_law hx ha ht hφ hc).2.2.1
  have he := hm.setIntegral_eq (i := ⟨s,hs,hst⟩) (j := ⟨t,ht,le_rfl⟩) hst hA
  simpa only [exponentialTest,SPDE.reverse,sub_self,functionV_zero,transform] using he.symm

theorem mean_before_borel {g : ℝ → ℝ}  (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hc : Continuous g) (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, eval (X t ω) g ∂P) =
      ∫ ω in A, eval (X s ω) (Heat.P (t-s) g) ∂P := by
  obtain ⟨B,hb⟩ := hg.bound
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w := fun n y => d n*g y
  have hw (n) : Data (w n) := hg.scale (hd n).le
  have hb' (n y) : |w n y| ≤ d n * B := by
    unfold w
    rw [abs_mul,abs_of_pos (hd _)]
    exact mul_le_mul_of_nonneg_left (hb _) (hd _).le
  have he (x) : Tendsto (fun n => w n x / d n) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_left₀ (g x) (hd n).ne').symm)
  have h₁ := (h.segment t).first_limit_set (hs.trans hst) A hd hl hw hb' he
  have h₂ := (h.segment s).first_limit_set hs A hd hl (fun n => (hw n).sol ha (t-s))
    (fun n => (hw n).estimate ha (hb' n) (t-s)) (sequential_response hg ha hd hl (sub_nonneg.mpr hst))
  apply tendsto_nhds_unique _ h₂
  apply h₁.congr'
  exact .of_forall fun n => by dsimp only; rw [laplace_from_process h ha (hw n) (continuous_const.mul hc) hs hst hA]

end Details

end Manuscript

#print axioms Manuscript.Details.laplace_from_process
#print axioms Manuscript.Details.mean_before_borel

