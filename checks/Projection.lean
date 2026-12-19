import checks.Energy

/-! The projection coefficient is conserved by testing contractivity on
every translate by the positive eigenfunction. In particular no unspecified
multiplicative constant appears in the rank-one estimate. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}

def gauged (a : ℝ) (u : SpaceTime) (r x : ℝ) :=
  r^Lambda a * state u r x

lemma power_two (ht : 0 < t) (d : ℝ) : t^(2*d) = (t^d)^2 := by
  rw [two_mul,rpow_add ht,sq]

lemma gauged_norm (a) (u) (ht : 0 < t) :
    normSq (gauged a u t) = t^(2*Lambda a)*normSq (state u t) := by
  simp only [normSq,gauged,mul_pow,integral_const_mul,power_two ht]

lemma gauged_dot (a) (u t) (f) :
    dot (gauged a u t) f = t^Lambda a * dot (state u t) f := by
  simp only [dot,gauged,mul_assoc,integral_const_mul]

lemma gauged_shift (Q : Frame a) (u : SpaceTime) (c : ℝ) (ht : 0 < t) :
    gauged a (shift Q u c) t =
      minus (gauged a u t) (c*(√(normSq Q.G.ψ)/Form.Z)) Q.G.unit := by
  ext x
  have ht' := rpow_pos_of_pos ht (Lambda a)
  rw [gauged,shift_state Q u _ ht,minus,minus,gauged,size,rpow_neg ht.le]
  field_simp

lemma all_slopes (h : ∀ c : ℝ, c * (a-b) ≤ D) : a = b := by
  by_contra hne
  have he := h ((D+1)/(a-b))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at he
  linarith

namespace Family
variable (H : Family Q s T u D)
include H

lemma gauged_mem (ht : t ∈ Icc s T) : MemLp (gauged a u t) 2 m :=
  (H.mem ht).const_mul _

lemma gauged_le (ht : s ≤ T) : normSq (gauged a u T) ≤ normSq (gauged a u s) := by
  rw [gauged_norm a u (H.hs.trans_le ht),gauged_norm a u H.hs]
  exact H.norm_contraction ht

theorem principal (ht : s ≤ T) :
    dot (gauged a u T) Q.G.unit = dot (gauged a u s) Q.G.unit := by
  apply all_slopes (D := normSq (gauged a u s) - normSq (gauged a u T))
  intro c
  let A := √(normSq Q.G.ψ)/Form.Z
  have ha : 0 < A := div_pos (sqrt_pos_of_pos Q.G.mass_pos) Z_pos
  let b := -(c/2)/A
  have he : b * (√(normSq Q.G.ψ)/Form.Z) = -(c/2) := div_mul_cancel₀ _ ha.ne'
  have hh : normSq (gauged a (shift Q u b) T) ≤ normSq (gauged a (shift Q u b) s) :=
    (H.subtract b ht).gauged_le ht
  rw [gauged_shift Q u _ (H.hs.trans_le ht),gauged_shift Q u _ H.hs,he,
    minus_norm (H.gauged_mem (right_mem_Icc.mpr ht)) Q.G.unit_mem.f_mem,
    minus_norm (H.gauged_mem (left_mem_Icc.mpr ht)) Q.G.unit_mem.f_mem] at hh
  linarith only [hh]

lemma residual_contraction (ht : s ≤ T) :
    T^(2*p a) * E Q u T ≤ s^(2*p a) * normSq (state u s) := by
  rcases ht.eq_or_lt with h|h
  · subst T
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (rpow_nonneg H.hs.le _)
  have hl : Tendsto (fun r : ℝ => r^(2*p a) * normSq (state u s))
      (𝓝[>] s) (𝓝 (s^(2*p a) * normSq (state u s))) :=
    (((continuousAt_id' s).rpow_const (.inl H.hs.ne')).mul continuousAt_const).continuousWithinAt
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr hr'
  have hs : s < r := hr
  have hrT := (show r < T from hr').le
  apply (H.contraction ⟨hs,hrT⟩).trans
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (H.hs.trans hs).le _)
  exact (sub_le_self _ (sq_nonneg _)).trans
    (gaussian_Jensen (H.sol.restrict le_rfl hrT) (Q.rate H.hs _) H.hs hs
      (H.mem (left_mem_Icc.mpr h.le)) (H.mem ⟨hs.le,hrT⟩))

theorem rank_one (ht : s ≤ T) :
    normSq (minus (gauged a u T) (dot (gauged a u s) Q.G.unit) Q.G.unit) ≤
      ((s/T)^delta a)^2 * normSq (gauged a u s) := by
  have hT := H.hs.trans_le ht
  have hp := H.hs
  have he := H.residual_contraction ht
  rw [← H.principal ht,← residual_eq (H.gauged_mem (right_mem_Icc.mpr ht))
    Q.G.unit_mem.f_mem Q.G.unit_norm,residual,
    gauged_norm a u hT,gauged_dot, mul_pow,← power_two hT,← mul_sub,
    gauged_norm a u hp,delta_eq Q.ha,← power_two (div_pos hp hT),
    div_rpow hp.le hT.le,mul_sub 2 (p a) (Lambda a),rpow_sub hp,rpow_sub hT]
  change T^(2*Lambda a) * E Q u T ≤ _
  have hh := rpow_pos_of_pos hT (2*p a)
  have hs' := rpow_pos_of_pos hp (2*Lambda a)
  have ht' := rpow_pos_of_pos hT (2*Lambda a)
  field_simp
  exact (mul_comm _ _).le.trans he

end Family

#print axioms StableHeat.Gap.Family.principal
#print axioms StableHeat.Gap.Family.rank_one
end StableHeat.Gap
