import StableHeat.Bands.Windows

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

lemma power_series (hc : 0 < c) (hb : 0 < b) (hd : c^d < 1) :
    HasSum (fun j : ℕ => (c^j*b)^d) (factor c d*b^d) := by
  have hu := (hasSum_geometric_of_lt_one (rpow_nonneg hc.le _) hd).mul_right (b^d)
  have he : (fun j : ℕ => (c^j*b)^d) = (fun j : ℕ => (c^d)^j*b^d) := by
    ext j
    rw [mul_rpow (by positivity) hb.le,← rpow_natCast_mul hc.le,
      mul_comm (j:ℝ),rpow_mul_natCast hc.le]
  rw [he]; exact hu

lemma iterate_sum {F G U : ℕ → ℝ} (hu : Summable U) (hg : Summable G)
    (hb : ∀ n, F n ≤ U n) (hf : ∀ n, F n ≤ F (n+1) + G n) :
    F 0 ≤ ∑' j : ℕ, G j := by
  have hk (n : ℕ) : F 0 ≤ F n + ∑ j ∈ Finset.range n, G j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hf n]
  have ht := hu.tendsto_atTop_zero.add hg.hasSum.tendsto_sum_nat
  rw [zero_add] at ht
  exact ge_of_tendsto' ht fun n => (hk n).trans (add_le_add_left (hb n) _)

lemma series_comparison {G V : ℕ → ℝ} (hv : Summable V)
    (hn : ∀ j, 0 ≤ G j) (hp : ∀ j, G j ≤ C * V j) :
    Summable G ∧ (∑' j : ℕ, G j) ≤ C * ∑' j : ℕ, V j := by
  have hs := hv.mul_left C
  have hg := hs.of_nonneg_of_le hn hp
  exact ⟨hg,(hg.tsum_le_tsum hp hs).trans_eq (tsum_mul_left)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.power_series
#print axioms Manuscript.Details.iterate_sum
#print axioms Manuscript.Details.series_comparison

