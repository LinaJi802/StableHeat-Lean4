import StableHeat.Weight.Jensen

/-! The integrated Jensen gap at a density time and its right limit. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
variable (q : Tune) {T s h : ℝ} {f g : ℝ → ℝ}

def initial (T s : ℝ) (f g : ℝ → ℝ) :=
  ∫ x, ratio T s x * value q f g x ∂spatialWeight
def smooth (T s h : ℝ) (f g : ℝ → ℝ) :=
  ∫ x, ratio T (s+h) x * smoothed q h x f g ∂spatialWeight
def fall (T s h : ℝ) (f g : ℝ → ℝ) :=
  initial q T s f g - smooth q T s h f g

lemma initial_nn (T s f g) : 0 ≤ initial q T s f g :=
  integral_nonneg fun _ => mul_nonneg (ratio_pos _ _ _).le (q.φ_nn _ _)
lemma smooth_nn (T s h f g) : 0 ≤ smooth q T s h f g :=
  integral_nonneg fun _ => mul_nonneg (ratio_pos _ _ _).le (q.φ_nn _ _)
lemma initial_budget (T s) (hf : Slice f) (hg : Slice g) :
    Budget spatialWeight (fun x => ratio T s x * value q f g x) (SPDE.total f + SPDE.total g) := by
  refine (slice_budget (value_slice q hf hg) T s).bigger ?_
  unfold SPDE.total
  rw [← integral_add hf.int hg.int]
  exact integral_mono (value_slice q hf hg).int (hf.int.add hg.int) (value_le q hf.nn hg.nn)

theorem fall_eq (hh : 0 < h) (hs : s+h ≤ T+1) (hf : Slice f) (hg : Slice g) :
    Integrable (fun x => ratio T (s+h) x * gap q h x f g) spatialWeight ∧
    (∫ x, ratio T (s+h) x * gap q h x f g ∂spatialWeight) = fall q T s h f g := by
  have hi := (slice_budget (av_slice (value_slice q hf hg) hh) T (s+h)).int
  have hj := (slice_budget (smoothed_slice q hh hf hg) T (s+h)).int
  simp only [gap,mul_sub]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,dual_weight (value_slice q hf hg) hh hs]
  rfl

lemma fall_nn (hh : 0 < h) (hs : s+h ≤ T+1) (hf : Slice f) (hg : Slice g) :
    0 ≤ fall q T s h f g := by
  rw [← (fall_eq q hh hs hf hg).2]
  exact integral_nonneg fun x => mul_nonneg (ratio_pos _ _ _).le (gap_nn q hh hf hg x)

lemma fall_budget (hh : 0 < h) (hs : s+h ≤ T+1) (hf : Slice f) (hg : Slice g) :
    Budget spatialWeight (fun x => ratio T (s+h) x * gap q h x f g)
      (SPDE.total f+SPDE.total g) := by
  obtain ⟨hi,he⟩ := fall_eq q hh hs hf hg
  exact ⟨ae_of_all _ fun _ => mul_nonneg (ratio_pos _ _ _).le (gap_nn q hh hf hg _),hi,
    he.trans_le ((sub_le_self _ (smooth_nn q T s h f g)).trans (initial_budget q T s hf hg).le)⟩

lemma av_limit (hf : Slice f) :
    ∀ᵐ x ∂spatialWeight, Tendsto (fun h => av h x f) (𝓝[>] 0) (𝓝 (f x)) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_P_limit hf.int hf.meas] with x hx
  exact hx.congr' (show ∀ᶠ h in 𝓝[>] 0, P h f x = av h x f from by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (av_eq hf.meas hh x).symm)

lemma ratio_limit (T s x) : Tendsto (fun h => ratio T (s+h) x) (𝓝[>] 0) (𝓝 (ratio T s x)) := by
  have hc : Continuous (fun h => ratio T (s+h) x) :=
    ((P_time ψ_bb ψ_cont x).comp (by fun_prop : Continuous fun h => T+1-(s+h))).div_const _
  simpa only [add_zero] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

lemma smooth_limit (hs : s ≤ T) (hf : Slice f) (hg : Slice g) :
    Tendsto (fun h => smooth q T s h f g) (𝓝[>] 0) (𝓝 (initial q T s f g)) := by
  let U := fun h x => ratio T (s+h) x * smoothed q h x f g
  let V := fun x => ratio T s x * value q f g x
  have hi (h) (hh : 0 < h) : Integrable (U h) spatialWeight :=
    (slice_budget (smoothed_slice q hh hf hg) T (s+h)).int
  have hj : Integrable V spatialWeight := (initial_budget q T s hf hg).int
  have ht : Tendsto (fun h => ∫ x, min (U h x) (V x) ∂spatialWeight)
      (𝓝[>] 0) (𝓝 (initial q T s f g)) := by
    refine tendsto_integral_filter_of_dominated_convergence V ?_ ?_ hj ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ((hi _ hh).inf hj).aestronglyMeasurable
    · filter_upwards with h
      filter_upwards with x
      have hn : 0 ≤ min (U h x) (V x) := le_min
        (mul_nonneg (ratio_pos _ _ _).le (q.φ_nn _ _))
        (mul_nonneg (ratio_pos _ _ _).le (q.φ_nn _ _))
      rw [Real.norm_eq_abs,abs_of_nonneg hn]
      exact min_le_right _ _
    · filter_upwards [av_limit hf,av_limit hg] with x hu hv
      have h' : Tendsto (fun h => U h x) (𝓝[>] 0) (𝓝 (V x)) :=
        (ratio_limit _ _ _).mul (q.φ_lim (hu.sub hv) (hu.add hv) (add_nonneg (hf.nn _) (hg.nn _)))
      simpa only [min_self] using h'.min (tendsto_const_nhds (x := V x))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact integral_mono ((hi _ hh).inf hj) (hi _ hh) fun _ => min_le_left _ _
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
    exact sub_nonneg.mp (fall_nn q hh.1 (add_le_add hs hh.2) hf hg)

lemma fall_limit (hs : s ≤ T) (hf : Slice f) (hg : Slice g) :
    Tendsto (fun h => fall q T s h f g) (𝓝[>] 0) (𝓝 0) := by
  simpa only [fall,sub_self] using (tendsto_const_nhds (x := initial q T s f g)).sub
    (smooth_limit q hs hf hg)

end StableHeat.Physical
