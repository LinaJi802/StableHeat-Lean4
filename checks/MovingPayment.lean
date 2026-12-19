import checks.TwoTimeWeight
import checks.ScoreDerivative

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

def weightedPay (ε T : ℝ) (P : Measure Ω) (X Y : Path Ω) (s h x) :=
  ratio T (s+h) x * pay q ε P X Y s h x

def weightedIncome (ε T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (s h x) :=
  ratio T (s+h) x * income q ε P a u v s h x

lemma weightedPay_cap (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (h/2) 1) (he : 0 ≤ ε) (x : ℝ) :
    DCap (fun r => weightedPay q ε T P X Y s r x) t (scoreCapAt T h μ) := by
  have hp := half_pos hh.1
  exact (ratio_slope hs ⟨hp.trans ht.1,ht.2⟩ x).product
    (pay_diff q hx hy hs.1 hp ht.1 he x).2.2
    ((ratio_control hs hh.1 x).bound t (Ioo_subset_Icc_self ht))
    (pay_abs q hx hy hs.1 hp ht.1.le he x)

lemma moving_product (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) (x) :
    deriv (fun r => weightedPay q ε T P X Y s r x) h =
      deriv (fun z => ratio T (z+h) x) s * pay q ε P X Y s h x +
        ratio T (s+h) x * deriv (fun r => pay q ε P X Y s r x) h := by
  have hf := (ratio_slope hs hh x).1.hasDerivAt
  have hg := (pay_diff q hx hy hs.1 (half_pos hh.1) (half_lt_self hh.1) he x).2.1.differentiableAt
  rw [ratio_moving hs.2 hh.2]
  exact (hf.mul hg.hasDerivAt).deriv

end StableHeat.Physical

#print axioms StableHeat.Physical.weightedPay_cap
#print axioms StableHeat.Physical.moving_product

