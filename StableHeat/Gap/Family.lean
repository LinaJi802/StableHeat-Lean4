import StableHeat.Gap.Mean

/-! Positive time strips on which the propagated solution admits a Gaussian majorant. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def kill (a : ℝ) (u : SpaceTime) (t y : ℝ) := -(Mix.potential a t y * u t y)

def envelope := renorm 1 (wide 0 1)

lemma envelope_nn (x) : 0 ≤ envelope x := div_nonneg
  (bell_pos _ _ zero_lt_one _).le (K_pos zero_lt_one _).le

lemma envelope_mem : MemLp envelope 2 m :=
  ((ball_iff zero_lt_one (wide_bb 0 zero_lt_one).meas).mp
    (ball_of_bound (D := 1) (wide_bb 0 zero_lt_one).meas zero_lt_one
      (by intro y; rw [abs_of_pos (bell_pos _ _ zero_lt_one _),one_mul]))).1

lemma renorm_wide (l : ℝ) (ht : 0 < t) (x) :
    renorm t (wide l t) x = t^(-l) * envelope x := by
  have hp := sqrt_pos_of_pos ht
  have hw := weight_pos x
  have hz := Z_pos
  rw [envelope,renorm,renorm,K_gauss ht,K_gauss zero_lt_one,wide,wide,bell,bell,
    amp_eq _ ht,mul_div_cancel_left₀ _ hp.ne']
  simp only [Real.sqrt_one,amp,one_rpow,one_mul,div_one]
  field_simp

lemma renorm_bound (ht : 0 < t) (h : ∀ y, |f y| ≤ D * wide l t y) (x) :
    |renorm t f x| ≤ D * (t^(-l) * envelope x) := by
  rw [← renorm_wide l ht,renorm,renorm,abs_div,abs_of_pos (K_pos ht _),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _) (K_pos ht _).le

lemma wide_integrable (l : ℝ) (ht : 0 < t) : Integrable (wide l t) := by
  have he : wide l t = fun x => √(3/2)/Z*t^(-l)*K (3/2*t) x := by
    ext x
    simpa only [show (1:ℝ)/(2*(3/2)) = 1/3 by norm_num] using belled l ht (show (0:ℝ) < 3/2 by norm_num) x
  rw [he]
  exact (K_simple (by positivity)).1.const_mul _

structure Family (Q : Frame a) (s T : ℝ) (u : SpaceTime) (D : ℝ) : Prop where
  hs : 0 < s
  hd : 0 ≤ D
  sol : Killed s T (Mix.potential a) u
  bd : ∀ t ∈ Icc s T, ∀ x, |u t x| ≤ D * wide (Lambda a) t x

namespace Family
variable {Q : Frame a} (H : Family Q s T u D)
include H

lemma meas (ht : t ∈ Icc s T) : Measurable (u t) := (H.sol.seg.bb t ht).meas

lemma int (ht : t ∈ Icc s T) : Integrable (u t) :=
  ((wide_integrable (Lambda a) (H.hs.trans_le ht.1)).const_mul D).mono'
    (H.meas ht).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact H.bd t ht x)

lemma mem (ht : t ∈ Icc s T) : MemLp (renorm t (u t)) 2 m :=
  ((ball_iff (H.hs.trans_le ht.1) (H.meas ht)).mp
    (ball_of_bound (H.meas ht) (H.hs.trans_le ht.1) (H.bd t ht))).1

lemma majorant (ht : t ∈ Icc s T) (x) :
    |renorm t (u t) x| ≤ D * s^(-Lambda a) * envelope x := by
  refine (renorm_bound (H.hs.trans_le ht.1) (H.bd _ ht) x).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos H.hs ht.1 (neg_nonpos.mpr Q.lam.le)) H.hd) (envelope_nn _)

lemma subtract (c : ℝ) (hst : s ≤ T) :
    Family Q s T (fun t y => u t y - c*Q.H t y) (D+|c| * Q.A) := by
  refine ⟨H.hs,add_nonneg H.hd (mul_nonneg (abs_nonneg _) Q.a_pos.le),
    H.sol.sub ((Q.eig H.hs hst).scale H.hs c),?_⟩
  intro t ht x
  have hp := H.hs.trans_le ht.1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (Q.pos hp _),add_mul,mul_assoc |c|]
  exact add_le_add (H.bd _ ht _) (mul_le_mul_of_nonneg_left (Q.H_wide hp _) (abs_nonneg _))

lemma source (ht : t ∈ Icc s T) (x) :
    |kill a u t x| ≤ (StableHeat.W a 0/s*D) * wide (Lambda a) t x := by
  have hp := H.hs.trans_le ht.1
  have hq := Q.W_pos (x/√t)
  have he : StableHeat.W a (x/√t) / t ≤ StableHeat.W a 0/s :=
    (div_le_div_of_nonneg_left hq.le H.hs ht.1).trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (Q.W_bd.bound _)) H.hs.le)
  rw [kill,abs_neg,abs_mul,Mix.potential,abs_of_pos (div_pos hq hp),mul_assoc]
  exact mul_le_mul he (H.bd _ ht _) (abs_nonneg _) (div_pos (Q.W_pos _) H.hs).le

lemma bounded : ∃ C, ∀ t ∈ Icc s T, ∀ x, |kill a u t x| ≤ C := by
  have hh := div_pos (Q.W_pos 0) H.hs
  refine ⟨(StableHeat.W a 0/s*D) * amp (Lambda a) s,fun t ht x => (H.source ht x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hh.le H.hd)
  exact (bell_le _ (by norm_num) (H.hs.trans_le ht.1) x).trans
    (rpow_le_rpow_of_nonpos H.hs ht.1 (by linarith [Q.lam]))

variable {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {τ Y : ι → ℝ}

lemma cont (hr : r ∈ Ioc s T) (ht : Tendsto τ L (𝓝 r))
    (h' : ∀ᶠ i in L, τ i ∈ Icc s T) (hy : Tendsto Y L (𝓝 y)) :
    Tendsto (fun i => u (τ i) (Y i)) L (𝓝 (u r y)) := by
  obtain ⟨_,h⟩ := H.bounded
  exact joint H.sol.seg h (fun _ => H.int) hr ht h' hy

lemma source_cont (hr : r ∈ Ioc s T) (ht : Tendsto τ L (𝓝 r))
    (h' : ∀ᶠ i in L, τ i ∈ Icc s T) (hy : Tendsto Y L (𝓝 y)) :
    Tendsto (fun i => kill a u (τ i) (Y i)) L (𝓝 (kill a u r y)) := by
  have hp := H.hs.trans hr.1
  have h₁ := Q.W_bd.continuous.continuousAt.tendsto.comp
    (hy.div ht.sqrt (sqrt_pos_of_pos hp).ne')
  exact ((h₁.div ht hp.ne').mul (H.cont hr ht h' hy)).neg

end Family

end StableHeat.Gap

