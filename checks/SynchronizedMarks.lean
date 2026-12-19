import checks.Coinciding

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper
variable {ξ : Mark} {H : Twin N μ η X Y u u'}

lemma eq_of_spread (S : Scene f g) (hv : Data V) (hp : ∀ y, 0 < V y)
    (he : spread V f g = 0) : f =ᵐ[volume] g := by
  have hh := (integral_eq_zero_iff_of_nonneg_ae (excess_nn S hv)
    (excess_int S hv).1).mp ((excess_int S hv).2.trans he)
  filter_upwards [hh] with y hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right (hp y).ne')

structure Synchronized (a : ℝ) (X Y : Path Ω) (u u' : Density Ω) (w : Ω) (ξ : Mark) : Prop
    extends Paired a X Y u u' w ξ where
  highRep : Represents (Paper.prior X w ξ.1) (u ξ.1 w)
  lowRep : Represents (Paper.prior Y w ξ.1) (u' ξ.1 w)
  samples : Scene (u ξ.1 w) (u' ξ.1 w)
  matching : mass (Paper.prior X w ξ.1) = mass (Paper.prior Y w ξ.1) →
    u ξ.1 w ξ.2.1 = u' ξ.1 w ξ.2.1

theorem synchronous (H : Twin N μ η X Y u u') (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ 1 → N.N w {p} ≠ 0 → Synchronized a X Y u u' w p := by
  filter_upwards [paired_ae H,represents_at_marks H.high ha zero_le_one,
    represents_at_marks H.low ha zero_le_one,matching_marks H ha] with w hw hx hy he p ht hp
  exact ⟨hw p ht hp,hx p ht hp,hy p ht hp,(he p ht hp).1,(he p ht hp).2⟩

namespace Synchronized
variable (U : Synchronized a X Y u u' w₀ ξ)
include U
omit m [IsProbabilityMeasure P]

lemma difference_eq (V) :
    difference (Paper.prior X w₀ ξ.1) (Paper.prior Y w₀ ξ.1) V =
      spread V (u ξ.1 w₀) (u' ξ.1 w₀) := by
  rw [difference,U.highRep.eval,U.lowRep.eval,spread]

lemma no_offset (hv : Data V) (hp : ∀ y, 0 < V y)
    (he : difference (Paper.prior X w₀ ξ.1) (Paper.prior Y w₀ ξ.1) V = 0) :
    dx a V (u ξ.1 w₀) (u' ξ.1 w₀) ξ.2.1 = 0 := by
  rw [U.difference_eq] at he
  have hh := integral_congr_ae (eq_of_spread U.samples hv hp he)
  have eq := U.matching (U.highRep.total.symm.trans (hh.trans U.lowRep.total))
  rw [dx,offset,eq,sub_self,mul_zero]

end Synchronized

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.eq_of_spread
#print axioms StableHeat.Growth.Sampling.synchronous
#print axioms StableHeat.Growth.Sampling.Synchronized.no_offset

