import StableHeat.End.Norm

/-! Contraction of the weighted norm between any two positive heat
times, proved on the finite measures themselves. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s h b T : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State} {f g : ℝ → ℝ}

lemma M_eq (μ : State) (h x) : M h x μ = convolution (μ : Measure ℝ) h x := by
  exact integral_congr_ae (ae_of_all _ fun y => heat_symm h x y)

lemma M_av (μ : State) (hh : 0 < h) (hb : 0 < b) (x) :
    M (h+b) x μ = av b x (fun y => M h y μ) := by
  rw [av_eq (state_slice hh μ).1.meas hb]
  simp_rw [M_eq,P_conv _ hb.le hh,add_comm b h]

lemma av_norm (hf : Slice f) (hg : Slice g) (hh : 0 < h) (x) :
    |av h x f - av h x g| ≤ av h x (fun y => |f y-g y|) := by
  have hk := (heatTest_data hh x).toBB
  unfold av pair
  rw [← integral_sub (hf.integral hk) (hg.integral hk)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [← sub_mul,abs_mul,abs_of_pos (heat_pos hh _ _)])

omit m in
lemma normAt_contract (X Y : Path Ω) (s) (hh : 0 < h) (hb : 0 < b) (ht : s+(h+b) ≤ T+1) (ω) :
    normAt T X Y s (h+b) ω ≤ normAt T X Y s h ω := by
  have hf := (state_slice hh (X s ω)).1
  have hg := (state_slice hh (Y s ω)).1
  have hu := sub_slice hf hg
  have hi := (norm_budget T X Y s (add_pos hh hb) ω).int
  rw [← add_assoc] at ht
  refine le_trans ?_ (dual_weight hu hb ht).le
  refine integral_mono hi (slice_budget (av_slice hu hb) T (s+h+b)).int ?_
  intro x
  simp only [normPair,heat,M_av _ hh hb,add_assoc]
  exact mul_le_mul_of_nonneg_left (av_norm hf hg hb x) (ratio_pos _ _ _).le

lemma distance_contract (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (hb : h ≤ b) (ht : s+b ≤ T+1) :
    distance T P X Y s b ≤ distance T P X Y s h := by
  rcases hb.eq_or_lt with rfl|hb
  · exact le_rfl
  refine integral_mono (distance_budget T hx hy hs (hh.trans hb)).int
    (distance_budget T hx hy hs hh).int ?_
  intro ω
  have he := normAt_contract X Y s hh (sub_pos.mpr hb) (T := T) (by rwa [add_sub_cancel]) ω
  rwa [add_sub_cancel] at he

end StableHeat.Physical
