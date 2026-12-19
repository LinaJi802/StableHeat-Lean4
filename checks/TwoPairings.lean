import checks.EnergyOnSet
import checks.ComparisonCosts

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

def profileCost (a d k : ℝ) (f g : ℝ → ℝ) :=
  below k (Both.sum f g) (Both.sum f g ^ d + bothF a f g)

lemma cost_nonneg (ha : a ∈ Ioo (1:ℝ) 2) (d k) (hf : Slice f) (hg : Slice g) :
    0 ≤ profileCost a d k f g := by
  have hu (y) : 0 ≤ F a y := (mul_pos (lowerF_pos ha) (K1_pos y)).le.trans (F_lower_direct ha y)
  exact below_nn _ _ (add_nonneg (rpow_nonneg (sum_nn hf hg) _)
    (add_nonneg (hf.pair_nn hu) (hg.pair_nn hu)))

lemma cost_measurable {S : Type*} [MeasurableSpace S] {U V : S → ℝ → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (d k)
    (hu : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry V)) :
    Measurable (fun w => profileCost a d k (U w) (V w)) :=
  below_meas (msum hu hv) (((msum hu hv).pow_const _).add
    ((mpair hu (mconst (F_bb_direct ha).meas)).add (mpair hv (mconst (F_bb_direct ha).meas)))) _

lemma pairings_le (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g)
    (hc : ∀ x, F a x ≤ C*K 2 x) :
    bothF a f g ≤ C*wide f g := by
  rw [wide,mul_add]
  exact add_le_add (pair_F_direct ha hf hc) (pair_F_direct ha hg hc)

lemma scaled_cost (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hh : 0 < h) (x k)
    (hf : Slice f) (hg : Slice g) (hc : ∀ x, F a x ≤ C*K 2 x) :
    profileCost a d k (rescale a h x f) (rescale a h x g) ≤
      (h^γ a)^(-d)*low d (k*h^γ a) (A h x f g) +
      C*((h^γ a)⁻¹*below (k*h^γ a) (A h x f g) (A (2*h) x f g)) := by
  have hp := rpow_pos_of_pos hh (γ a)
  have hm := A_nn hh hf.nn hg.nn x
  have he := pairings_le ha (rescaled_slice a hh x hf) (rescaled_slice a hh x hg) hc
  rw [wide_eq _ hh,div_eq_inv_mul] at he
  simp only [profileCost,sum_eq _ hh,below,div_le_iff₀ hp]
  split
  next hu =>
    rw [low_eq hd hm hu,div_rpow hm hp.le,rpow_neg hp.le,div_eq_inv_mul]
    exact add_le_add le_rfl he
  next hu =>
    have h0 : A h x f g ∉ Ioc 0 (k*h^γ a) := fun hr => hu hr.2
    simp [low,h0]

end Details

end Manuscript

#print axioms Manuscript.Details.cost_nonneg
#print axioms Manuscript.Details.cost_measurable
#print axioms Manuscript.Details.pairings_le
#print axioms Manuscript.Details.scaled_cost
