import checks.HeatStrongOne

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

lemma smoothed_difference (hf : Slice f) (hg : Slice g) (hh : 0 < h) (x) :
    |smoothed q h x f g - value q f g x| ≤
      3*(|av h x f-f x| + |av h x g-g x|) := by
  have he := q.lip (f x-g x) (D h x f g) (add_nonneg (hf.nn x) (hg.nn x))
    (A_nn hh hf.nn hg.nn x)
  refine he.trans ?_
  rw [D,A,sub_sub_sub_comm,add_sub_add_comm]
  linarith only [abs_sub (av h x f-f x) (av h x g-g x),
    abs_add_le (av h x f-f x) (av h x g-g x)]

lemma smoothed_L1 (hf : Slice f) (hg : Slice g) :
    Tendsto (fun h => ∫ x, |smoothed q h x f g - value q f g x|)
      (𝓝[>] 0) (𝓝 0) := by
  have hu := ((av_L1 hf).add (av_L1 hg)).const_mul 3
  rw [zero_add,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hi : Integrable (fun x => |av h x f - f x|) := ((av_slice hf hh).int.sub hf.int).abs
  have hj : Integrable (fun x => |av h x g - g x|) := ((av_slice hg hh).int.sub hg.int).abs
  rw [← integral_add hi hj,← integral_const_mul]
  exact integral_mono (((smoothed_slice q hh hf hg).int.sub (value_slice q hf hg).int).abs)
    ((hi.add hj).const_mul _) (smoothed_difference q hf hg hh)

end StableHeat.Physical

#print axioms StableHeat.Physical.smoothed_difference
#print axioms StableHeat.Physical.smoothed_L1

