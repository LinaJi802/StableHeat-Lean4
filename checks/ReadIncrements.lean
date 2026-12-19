import checks.ReadWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {I : Type*} [i : MeasurableSpace I] {Λ : Measure I}
  {U V : I → ℝ → ℝ} {F G : I → ℝ}
variable {J W : I → ℝ → ℝ} {b l L M : ℝ} {event : I → Prop}
open Classical

variable {H : I → ℝ → ℝ} (hy : ReadOn Λ U) (hl : ReadOn Λ V)
    (hj : ReadOn Λ J) (hg : ReadOn Λ W)
    (ht : AEMeasurable F Λ) (hf : AEMeasurable G Λ) (hs : 0 ≤ u-L)
include hy hl hj hg ht hf hs

lemma ReadOn.discounted (hc : 0 ≤ C) (M) :
    AEMeasurable (fun p => testedReduction C L M (F p) u (U p) (V p) (J p) (W p) (G p)) Λ := by
  have h₁ := hj.reduction hs C
  have h₂ := (discount_rule hc (u-L) u).read hj hs
  have h₃ := hl.exp
  exact (h₁.mul h₃).gated ((h₂.mul h₃).add (h₁.mul hg)) (aemeasurable_const.min hf)
    hs (hy.gate hl ht hs M)

lemma ReadOn.test (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hh : ReadOn Λ H) (M) :
    AEMeasurable (fun p => testIncrement a C b L M (F p) u (U p) (V p) (J p)
      (H p) (W p) (G p)) Λ := by
  have h₁ := hj.survival hs a C b u
  have h₂ := (survival_rule ha hc hb u (u-L)).read hj hs
  exact (h₁.mul hh).gated ((h₂.mul hh).add (h₁.mul hg)) (aemeasurable_const.min hf)
    hs (hy.gate hl ht hs M)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.discounted
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.test

