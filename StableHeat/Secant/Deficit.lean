import StableHeat.Secant.Lower
import StableHeat.Mixing.Gap

/-! Comparison with the limiting self-similar killing rate. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def base (a ε t x : ℝ) := a*pointV a (pulse a ε) t x ^ (a-1)

lemma tail_cost (hs : 0 < s) (hst : s ≤ t) (hC : 0 ≤ C) (hd : 0 < d) (hh : 0 < h)
    (he : ∀ r ∈ Icc s t, ∀ y, W r y - V r y ≤ C*(h/r)^d/r) :
    Cost s t V W (C/d * (h/s)^d) := by
  rw [div_rpow hh.le hs.le,div_eq_mul_inv (h^d),← rpow_neg hs.le,← mul_assoc]
  apply Cost.power _ (by positivity) (hs.trans_le hst)
  intro r hr y
  have hp := hs.trans_le hr.1
  refine (he _ hr _).trans (le_of_eq ?_)
  rw [div_rpow hh.le hp.le,rpow_sub hp,rpow_neg hp.le,rpow_one]
  field_simp

lemma base_le (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    a * pointV a L t x ^ (a-1) ≤ potential a t x := by
  have h := (canonical a ha).dominates (canonical_even ha) hL ht x
  have hb := mul_le_mul_of_nonneg_left (rpow_le_rpow ((point_mild ha hL).nn _ ht x) h
    (sub_nonneg.mpr ha.1.le)) (zero_lt_one.trans ha.1).le
  rw [(canonical a ha).self_power ht,← mul_div_assoc,← Profile.W,← W_eq ha] at hb
  exact hb

lemma deficit (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ ε > 0, ∀ t > 0, ∀ x, potential a t x - base a ε t x ≤ C*(ε/t)^θ a/t := by
  have hp := zero_lt_one.trans ha.1
  obtain ⟨C,hC,h⟩ := point_deficit ha (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨a*C^(a-1),by positivity,fun ε hε t ht x => ?_⟩
  let L := pulse a ε * t^γ a
  have hL := pulse_pos a hε
  have hL' : 0 < L := mul_pos hL (rpow_pos_of_pos ht _)
  obtain ⟨hn,he⟩ := h L hL' (x/√t)
  simp only [neg_zero,zero_mul,exp_zero,mul_one] at he
  have hb := (point_mild ha hL'.le).nn _ zero_lt_one (x/√t)
  have hh := (diff_power ha hb (sub_nonneg.mp hn)).trans
    (rpow_le_rpow hn he (sub_nonneg.mpr ha.1.le))
  have hpow : L = (ε/t)^(-γ a) := by
    rw [div_rpow hε.le ht.le,rpow_neg ht.le,div_inv_eq_mul]; rfl
  have hq := gamma_q (l := Lambda a) ha
  rw [mul_rpow hC.le (rpow_nonneg hL'.le _),← rpow_mul hL'.le,hpow,
    ← rpow_mul (div_pos hε ht).le,show -γ a * (-q a (Lambda a)*(a-1)) = θ a by
      unfold θ; linear_combination (a-1)*hq] at hh
  rw [← hpow] at hh
  rw [base,point_scaling ha hL.le ht, factor_power ha.1 ht hb,potential,StableHeat.W,
    ← mul_div_assoc,← sub_div,← mul_sub,mul_assoc a (C^(a-1))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hp.le) ht.le

lemma floor_rate (ha : a ∈ Ioo (1:ℝ) 2) (hε : 0 < ε) (hf : Data f) (hd : 0 ≤ δ)
    (ht : 0 < t) (x) : base a ε t x ≤ θrate a (pulse a ε) δ f t x := by
  have hL := (pulse_pos a hε).le
  have H : Input a (pulse a ε) f := ⟨ha,hL,hf⟩
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow ((point_mild ha hL).nn _ ht x)
    (H.dominates ht x) (sub_nonneg.mpr ha.1.le)) (zero_lt_one.trans ha.1).le).trans
      (slope_bounds ha (H.nn ht x) (H.up hd ht x)).1

lemma ceiling_rate (ha : a ∈ Ioo (1:ℝ) 2) (hε : 0 < ε) (hd : 0 ≤ δ)
    (ht : 0 < t) (x) : θrate a (pulse a ε) δ zero t x ≤ potential a t x := by
  have H : Input a (pulse a ε) zero := ⟨ha,(pulse_pos a hε).le,data_zero⟩
  refine (slope_bounds ha (H.nn ht _) (H.up hd ht _)).2.trans ?_
  rw [Y_zero]
  exact base_le ha (add_nonneg H.hL hd) ht x

structure Model (a : ℝ) extends Frame a where
  gap_est : Decay toFrame (3*omega a)
  D : ℝ
  Dpos : 0 < D
  B₀ : ℝ
  Bpos : 0 < B₀
  balance : ∀ ε > 0, ∀ t > 0, ∀ x,
    potential a t x - base a ε t x ≤ D*(ε/t)^θ a/t
  uniform : ∀ {s t : ℝ} {u : SpaceTime}, 0 < s → s ≤ t → Killed s t (potential a) u →
    ∀ d ≥ 0, (∀ y, u s y ≤ d * wide (Lambda a) s y) →
    ∀ x, u t x ≤ B₀ * d * wide (Lambda a) t x

lemma model (ha : a ∈ Ioo (1:ℝ) 2) : Nonempty (Model a) := by
  obtain ⟨Q,hQ⟩ := mixing_rate ha
  obtain ⟨D,hD,h⟩ := deficit ha
  obtain ⟨B,hB,hb⟩ := Q.upper_all
  exact ⟨Q,hQ,D,hD,B,hB,h,hb⟩

namespace Model
variable (M : Model a)
def fee := M.D/θ a
lemma fee_pos : 0 < M.fee := div_pos M.Dpos (theta_range M.ha).1

lemma cost (hε : 0 < ε) (hs : 0 < s) (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ V r y) :
    Cost s t V (potential a) (M.fee * (ε/s)^θ a) :=
  tail_cost hs hst M.Dpos.le (theta_range M.ha).1 hε (fun r hr y =>
    (sub_le_sub_left (h r hr y) _).trans (M.balance _ hε _ (hs.trans_le hr.1) y))

lemma cover (hε : 0 < ε) (hs : ε ≤ s) (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ V r y) :
    Cost s t V (potential a) M.fee :=
  (M.cost hε (hε.trans_le hs) hst h).mono (mul_le_of_le_one_right M.fee_pos.le
    (rpow_le_one (div_nonneg hε.le (hε.trans_le hs).le)
      ((div_le_one (hε.trans_le hs)).mpr hs) (theta_range M.ha).1.le))

def pay := exp M.fee * M.B₀
lemma pay_pos : 0 < M.pay := mul_pos (exp_pos _) M.Bpos

lemma propagate (hε : 0 < ε) (hs : ε ≤ s) (hst : s ≤ t)
    (hw : RateOn s t V) (h : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ V r y)
    (hu : Sub s t V u) (hC : 0 ≤ C) (h₀ : ∀ y, u s y ≤ C * wide (Lambda a) s y) (x) :
    u t x ≤ M.pay * C * wide (Lambda a) t x := by
  have hp := hε.trans_le hs
  have hf : Data (fun y => C * wide (Lambda a) s y) :=
    ⟨(wide_bb _ hp).scale _,fun y => mul_nonneg hC (bell_pos _ _ hp _).le⟩
  obtain ⟨v,hv,hv₀,hn⟩ := M.toFrame.solve hf hp t
  have hh := hu.compare hv.seg hp hst hw hn (by rwa [hv₀])
    (fun _ _ _ => le_rfl) (M.cover hε hs hst h) x
  rw [pay,mul_assoc (exp _),mul_assoc (exp _)]
  exact hh.trans (mul_le_mul_of_nonneg_left (M.uniform hp hst hv C hC
    (by rw [hv₀]; exact fun _ => le_rfl) _) (exp_pos _).le)

end Model
end StableHeat.Mix
