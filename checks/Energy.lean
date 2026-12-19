import StableHeat.Gap

/-! Gaussian contractivity including the ground mode. At the left endpoint
use domination by heat followed by Gaussian Jensen. This does not assume
continuity of the Borel initial data. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}

lemma abs_data (hf : BB f) : Data (fun x => |f x|) := by
  obtain ⟨C,hb⟩ := hf.bound
  refine ⟨⟨by simpa only [Real.norm_eq_abs] using hf.meas.norm,C,?_⟩,fun _ => abs_nonneg _⟩
  exact fun x => by rw [abs_abs]; exact hb x

lemma normSq_mono (hf : MemLp f 2 m) (hg : MemLp g 2 m) (h : ∀ x, |f x| ≤ g x) :
    normSq f ≤ normSq g :=
  integral_mono (square_int hf) (square_int hg) (fun x =>
    sq_le_sq.mpr ((h x).trans (le_abs_self _)))

lemma renorm_abs (ht : 0 < t) (f : ℝ → ℝ) :
    renorm t (fun y => |f y|) = fun z => |renorm t f z| := by
  ext z
  rw [renorm,renorm,abs_div,abs_of_pos (K_pos ht _)]

lemma renorm_mono (ht : 0 < t) (h : ∀ y, |f y| ≤ g y) (z) :
    |renorm t f z| ≤ renorm t g z := by
  rw [renorm,renorm,abs_div,abs_of_pos (K_pos ht _)]
  exact div_le_div_of_nonneg_right (h _) (K_pos ht _).le

lemma normSq_abs (f : ℝ → ℝ) : normSq (fun x => |f x|) = normSq f := by simp [normSq]

lemma gaussian_Jensen (H : Killed s T V u) (hr : RateOn s T V) (hs : 0 < s) (ht : s < T)
    (hi : MemLp (state u s) 2 m) (hf : MemLp (state u T) 2 m) :
    normSq (state u T) ≤ normSq (state u s) := by
  have hb := abs_data (H.seg.bb s (left_mem_Icc.mpr ht.le))
  have hi' : MemLp (renorm s (fun y => |u s y|)) 2 m := by
    rw [renorm_abs hs]
    simpa only [Real.norm_eq_abs] using! hi.norm
  obtain ⟨v,hv,h⟩ := heat_energy hs ht hb.meas hi'
  rw [renorm_abs hs,normSq_abs] at h
  have hu := signed_upper H hs ht.le hr hb (fun _ => le_rfl)
  have hv' : 0 ≤ normSq v := integral_nonneg fun _ => sq_nonneg _
  exact (normSq_mono hf hv.f_mem (renorm_mono (hs.trans ht) hu)).trans
    ((le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (sub_nonneg.mpr ht.le) hs.le) hv')).trans h)

namespace Family
variable (H : Family Q s T u D)
include H

lemma norm_upper (hr : r ∈ Ioo s T) :
    Upper (fun t => normSq (state u t)) r (-(2*Lambda a/r)*normSq (state u r)) := by
  have hp := H.hs.trans hr.1
  have hv := H.free_limit hr
  have hh : Approach (𝓝[>] r) (state u) (state u r) :=
    H.state_limit ⟨hr.1,hr.2.le⟩ (τ := id) nhdsWithin_le_nhds ((nearby hr hp).mono
      (fun _ h => h.1))
  let k := 2/r*(p a-Lambda a)*E Q u r
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (Lambda_bounds Q.ha).2.le))
    (residual_nn (H.mem (Ioo_subset_Icc_self hr)) Q.G.unit_mem.f_mem Q.G.unit_norm)
  refine ⟨fun t => boundStep Q u r t+k,?_,?_⟩
  · have he := (((H.change_limit hr).pair (hh.add hv)).sub (lower_limit (Q := Q) hv)).add_const k
    rw [source_pair] at he
    have hid : -(2 / r) * toll (StableHeat.W a) (state u r) - lower Q r (state u r) + k =
        -(2*Lambda a/r)*normSq (state u r) := by
      unfold k E residual lower
      ring
    rw [hid] at he
    exact he
  filter_upwards [nearby hr hp] with t ht
  exact (H.norm_slope hr ⟨ht.2.1,ht.1.2⟩).trans (le_add_of_nonneg_right hk)

lemma norm_cont : ContinuousOn (fun t => normSq (state u t)) (Ioc s T) := by
  intro r hr
  have h := H.state_limit hr (τ := id) (L := 𝓝[Ioc s T] r) nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono (fun _ ht => Ioc_subset_Icc_self ht))
  exact h.norm

lemma norm_interior (hr : r ∈ Ioc s T) :
    T^(2*Lambda a) * normSq (state u T) ≤ r^(2*Lambda a) * normSq (state u r) :=
  decay_of_upper (f := fun t => normSq (state u t)) (H.hs.trans hr.1) hr.2
    (H.norm_cont.mono fun _ hb => ⟨hr.1.trans_le hb.1,hb.2⟩)
    (fun _ h => H.norm_upper ⟨hr.1.trans_le h.1,h.2⟩)

theorem norm_contraction (ht : s ≤ T) :
    T^(2*Lambda a) * normSq (state u T) ≤ s^(2*Lambda a) * normSq (state u s) := by
  rcases ht.eq_or_lt with h|h
  · rw [h]
  have hl : Tendsto (fun r : ℝ => r^(2*Lambda a) * normSq (state u s))
      (𝓝[>] s) (𝓝 (s^(2*Lambda a) * normSq (state u s))) :=
    (((continuousAt_id' s).rpow_const (.inl H.hs.ne')).mul continuousAt_const).continuousWithinAt
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr hr'
  have hs : s < r := hr
  have hrT := (show r < T from hr').le
  exact (H.norm_interior ⟨hs,hrT⟩).trans (mul_le_mul_of_nonneg_left
    (gaussian_Jensen (H.sol.restrict le_rfl hrT) (Q.rate H.hs _) H.hs hs
      (H.mem (left_mem_Icc.mpr h.le)) (H.mem ⟨hs.le,hrT⟩))
    (rpow_nonneg (H.hs.trans hs).le _))

end Family

#print axioms StableHeat.Gap.Family.norm_contraction
end StableHeat.Gap
