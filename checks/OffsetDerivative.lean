import checks.StaticTestValue

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma score_dir (μ ν : State) (hh : 0 < h) (he : 0 ≤ ε) (x) :
    HasDerivAt (fun r => q.φ (M r x μ-M r x ν) (M r x μ+M r x ν+ε))
      (q.grad (M h x μ-M h x ν) (M h x μ+M h x ν+ε)
        (deriv (fun t => M t x μ) h - deriv (fun t => M t x ν) h)
        (deriv (fun t => M t x μ) h + deriv (fun t => M t x ν) h)) h := by
  rcases (add_nonneg (add_nonneg (M_nn hh x μ) (M_nn hh x ν)) he).eq_or_lt with hz|hp
  · have hz' : M h x μ+M h x ν = 0 :=
      le_antisymm (by linarith only [hz,he]) (add_nonneg (M_nn hh x μ) (M_nn hh x ν))
    obtain ⟨rfl,rfl⟩ := zero_pair_states hh hz'
    simp [M,SPDE.eval,Tune.grad,hasDerivAt_const]
  have h₁ := (M_slope hh x μ).2.differentiableAt.hasDerivAt
  have h₂ := (M_slope hh x ν).2.differentiableAt.hasDerivAt
  have hd := (h₁.sub h₂).prodMk ((h₁.add h₂).add_const ε)
  have hg := true_gradient q (M h x μ-M h x ν) hp
  have h₃ := hg.1.hasFDerivAt.comp_hasDerivAt h hd
  rw [hg.2] at h₃
  exact h₃

omit m in
lemma offset_deriv (X Y : Path Ω) (s) (hh : 0 < h) (he : 0 ≤ ε) (x w) :
    HasDerivAt (fun r => offset q ε X Y s r x w)
      ((shifted q ε).dir (probe X Y s h x w) (slopePair (X s w) (Y s w) h x)) h := by
  simp only [offset_eq,shifted_dir]
  exact score_dir q _ _ hh he _

end StableHeat.Physical

#print axioms StableHeat.Physical.score_dir
#print axioms StableHeat.Physical.offset_deriv

