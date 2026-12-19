import checks.JensenNorms

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

lemma fall_mass_two (hh : 0 < h) (hs : s+h ≤ T+1) (hf : Slice f) (hg : Slice g) :
    ‖fall q T s h f g‖ ≤ 2*(SPDE.total f + SPDE.total g) := by
  have hi := av_slice (value_slice q hf hg) hh
  have hj := smoothed_slice q hh hf hg
  obtain ⟨hb,he⟩ := fall_eq q hh hs hf hg
  rw [weighted] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (fall_nn q hh hs hf hg),← he]
  refine le_trans ?_ (both_norms q hh hf hg)
  rw [← integral_add hi.int.norm hj.int.norm]
  refine integral_mono ((weight_int _ _ _).mp hb) (hi.int.norm.add hj.int.norm) (fun x => ?_)
  exact (mul_le_of_le_one_left (gap_nn q hh hf hg x) (omega_le _ _ _)).trans
    ((le_abs_self _).trans (by rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact abs_sub _ _))

lemma fall_L1 (hs : s ≤ T) (hf : Slice f) (hg : Slice g) :
    Tendsto (fun h => fall q T s h f g) (𝓝[>] 0) (𝓝 0) := by
  have hp := (av_L1 (value_slice q hf hg)).add (smoothed_L1 q hf hg)
  rw [zero_add] at hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
    exact fall_nn q hh.1 (add_le_add hs hh.2) hf hg
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  exact fall_L1_bound q hh.1 (add_le_add hs hh.2) hf hg

end StableHeat.Physical

#print axioms StableHeat.Physical.fall_mass_two
#print axioms StableHeat.Physical.fall_L1

