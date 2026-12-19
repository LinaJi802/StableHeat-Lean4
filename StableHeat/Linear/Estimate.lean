import StableHeat.Linear.Transport
import StableHeat.Heat.PointLimit

/-!
# The mild version of the linear estimate

It suffices for the nonlinear difference quotient to be a transported
trajectory. The supersolution is the one in the proof for classical tests.
-/
noncomputable section
namespace StableHeat.Linear
open Real Set MeasureTheory Filter Topology Heat Shooting
variable {a c d L H η t s D : ℝ} {u F : SpaceTime}

theorem barrier (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : 0 < d) (hd' : d < 1/2) :
    ∃ M > 0, ∀ L ≥ c, ∀ D ≥ 0, ∃ v G : SpaceTime, Trajectory v G ∧
      (∀ x, D*E d x ≤ v 1 x) ∧ (∀ r > 0, ∀ x, -(kill a L r x * v r x) ≤ G r x) ∧
      ∀ t ≥ 1, ∀ x, v t x ≤ M*D*t^(-(Lambda a+1/2)) := by
  obtain ⟨g⟩ := Lambda_ground ha
  have he : Function.Even (W a) := by
    rw [W_eq ha]
    exact (canonical a ha).W_even (canonical_even ha)
  have hv : Form.Bounded (W a) := by
    rw [W_eq ha]
    exact Form.profile_bounded _ (canonical_even ha)
  have hn (x) : 0 ≤ W a x := by rw [W_eq ha]; exact ((canonical a ha).W_pos x).le
  obtain ⟨r,hr,B,hB,hb⟩ := kill_error ha hc
  obtain ⟨K,hK,hk⟩ := tail_absorb g hd hd' r
  let C := (B+K)/r
  obtain ⟨M,hM,hm⟩ := bounded g hr hd (show 0 < C by unfold C; positivity)
  exact ⟨M,hM,fun L hL D hD => ⟨_,_,transport g hv he hd D C r,initial g hD C r _,
    fun t ht x => super g he hn ht hD hK.le (div_mul_cancel₀ _ hr.ne') hk x _ (hb L hL t ht x),
    hm D hD⟩⟩

lemma affine_eq (H d η y r x : ℝ) (u : SpaceTime) :
    affine H⁻¹ d η y u r x = d * u ((r+η)/H) ((x-y)/√H) := by
  rw [affine,inv_mul_eq_div,sqrt_inv,inv_mul_eq_div]

lemma affine_super (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hH : 0 < H)
    (h : ∀ r > 0, ∀ x, -(kill a (L*H^γ a) r x * u r x) ≤ F r x)
    (y : ℝ) (ht : 0 < t+η) (x) :
    -(kill a L (t+η) (x-y) * affine H⁻¹ (H^(-p a)) η y u t x) ≤
      affine H⁻¹ (H^(-p a)*H⁻¹) η y F t x := by
  have hs := div_pos ht hH
  have e := h _ hs ((x-y)/√H)
  rw [kill_scaled ha hL hH hs,mul_div_cancel₀ _ hH.ne',
    mul_div_cancel₀ _ (sqrt_pos_of_pos hH).ne'] at e
  rw [affine_eq,affine_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ H^(-p a)*H⁻¹))
  apply le_of_eq
  field_simp

lemma kill_strip (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s)
    (he : 0 ≤ η) (y t : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Icc s t, ∀ x, kill a L (r+η) (x-y) ∈ Icc (0:ℝ) C := by
  have ha' := (zero_lt_one.trans ha.1).le
  have hz := Form.Z_pos
  refine ⟨a*(L*(Form.Z/√s))^(a-1),by positivity,fun r hr x => ?_⟩
  have hh := hr.1.trans (le_add_of_nonneg_right he)
  have hp := hs.trans_le hh
  refine ⟨kill_nn ha hL hp _,mul_le_mul_of_nonneg_left (rpow_le_rpow
    ((point_mild ha hL).nn _ hp _) ?_ (sub_nonneg.mpr ha.1.le)) ha'⟩
  exact ((point_mild ha hL).within.le _ hp _).trans (point_est hL hs hh _)

theorem weak_linear (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : 0 < d) (hd' : d < 1/2) :
    ∃ M > 0, ∀ s > 0, ∀ η ≥ 0, ∀ H : ℝ, H = s+η → ∀ L : ℝ, c ≤ L*H^γ a →
      ∀ D ≥ 0, ∀ y : ℝ, ∀ u F : SpaceTime, Trajectory u F →
      (∀ r ≥ s, ∀ x, F r x ≤ -(kill a L (r+η) (x-y)*u r x)) →
      (∀ x, u s x ≤ H^(-p a)*(D*E d ((x-y)/√H))) →
      ∀ t ≥ s, ∀ x, u t x ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-(Lambda a+1/2)) := by
  obtain ⟨M,hM,hm⟩ := barrier ha hc hd hd'
  refine ⟨M,hM,fun s hs η hη H he L hL D hD y u F h hu hi t ht x => ?_⟩
  have hH : 0 < H := he.symm ▸ add_pos_of_pos_of_nonneg hs hη
  have hl := nonneg_of_mul_nonneg_left (hc.le.trans hL) (rpow_pos_of_pos hH _)
  obtain ⟨v,G,hv,h₀,h₁,h₂⟩ := hm _ hL D hD
  obtain ⟨C,hC,hk⟩ := kill_strip ha hl hs hη y t
  have hv' := hv.affine (inv_pos.mpr hH) hη (H^(-p a)) y
  have hi' (z) : u s z ≤ affine H⁻¹ (H^(-p a)) η y v s z := by
    rw [affine_eq,← he,div_self hH.ne']
    exact (hi z).trans (mul_le_mul_of_nonneg_left (h₀ _) (by positivity))
  have hp := add_pos_of_pos_of_nonneg (hs.trans_le ht) hη
  have h₃ : 1 ≤ (t+η)/H := (one_le_div hH).mpr (by linarith only [ht,he])
  apply (h.linear hv' hs ht hC hi' hk (fun _ hr => hu _ hr.1)
    (fun _ hr => affine_super ha hl hH h₁ y (add_pos_of_pos_of_nonneg (hs.trans_le hr.1) hη)) x).trans
  rw [affine_eq]
  apply (mul_le_mul_of_nonneg_left (h₂ _ h₃ _) (rpow_nonneg hH.le (-p a))).trans_eq
  rw [div_rpow hp.le hH.le,rpow_neg hH.le,rpow_neg hH.le,ρ,rpow_sub hH]
  field_simp

end StableHeat.Linear
