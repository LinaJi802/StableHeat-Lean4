import checks.OrderedAtoms

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Pathwise simultaneous jumps at actual Poisson marks. The prior
state is always evaluated on the left, the density at the predictable mark. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper
variable {ξ : Mark} {H : Twin N μ η X Y u u'}

structure Paired (a : ℝ) (X Y : Path Ω) (u u' : Density Ω) (w : Ω) (ξ : Mark) : Prop where
  time : ξ.1 ∈ Ioc 0 1
  mark : 0 < ξ.2.2
  low : 0 ≤ u' ξ.1 w ξ.2.1
  order : u' ξ.1 w ξ.2.1 ≤ u ξ.1 w ξ.2.1
  highJump : X ξ.1 w = Cut.place (Paper.prior X w ξ.1) ξ.2.1
      (root a (u ξ.1 w ξ.2.1) * ξ.2.2)
  lowJump : Y ξ.1 w = Cut.place (Paper.prior Y w ξ.1) ξ.2.1
      (root a (u' ξ.1 w ξ.2.1) * ξ.2.2)

theorem paired_ae (H : Twin N μ η X Y u u') :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ 1 → N.N w {p} ≠ 0 → Paired a X Y u u' w p := by
  filter_upwards [N.simple_marks,ordered_atoms H,segment_at_atom H.high zero_le_one,
    segment_at_atom H.low zero_le_one] with w hw h₁ h₂ h₃ p ht hp
  obtain ⟨hs,hz⟩ := (hw.atom hp).1
  exact ⟨⟨hs,ht⟩,hz,H.low.nonneg _ _ _,h₁ _ ht hp,h₂ _ ⟨ht,hp⟩,h₃ _ ⟨ht,hp⟩⟩

namespace Paired
variable (U : Paired a X Y u u' w₀ ξ)
include U
omit m [IsProbabilityMeasure P]

lemma old (hf : BB f) :
    SPDE.eval (Y ξ.1 w₀) f = SPDE.eval (Paper.prior Y w₀ ξ.1) f +
      bg a f (u' ξ.1 w₀) ξ.2.1 * ξ.2.2 := by
  rw [U.lowJump,Cut.place_eval _ _ (mul_nonneg (root_nonneg _ U.low) U.mark.le) hf,bg,base]
  ring

lemma gap (hf : BB f) :
    difference (X ξ.1 w₀) (Y ξ.1 w₀) f =
      difference (Paper.prior X w₀ ξ.1) (Paper.prior Y w₀ ξ.1) f +
      dx a f (u ξ.1 w₀) (u' ξ.1 w₀) ξ.2.1 * ξ.2.2 := by
  rw [difference,U.highJump,Cut.place_eval _ _
    (mul_nonneg (root_nonneg _ (U.low.trans U.order)) U.mark.le) hf,U.old hf,
    difference,bg,base,dx,offset]
  ring

lemma offset_nn (ha : 0 < a) (hv : Data f) :
    0 ≤ dx a f (u ξ.1 w₀) (u' ξ.1 w₀) ξ.2.1 :=
  mul_nonneg (hv.nn _) (sub_nonneg.mpr (Jump.root_mono ha U.low U.order))
end Paired

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.paired_ae
#print axioms StableHeat.Growth.Sampling.Paired.old
#print axioms StableHeat.Growth.Sampling.Paired.gap
#print axioms StableHeat.Growth.Sampling.Paired.offset_nn

