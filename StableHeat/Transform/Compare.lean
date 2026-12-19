import StableHeat.Transform.Normalization

/-! Weight and multiplier estimates before the difference-quotient limit. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}


lemma Z_cost (μ : State) (x) (hf : Data f) (hg : Data g)
    (he : ∀ y, f y ≤ g y) (hb : ∀ y, g y - f y ≤ C) :
    |Z μ x g - Z μ x f| ≤ C*mass μ := by
  have h₁ : obs μ x f ≤ obs μ x g :=
    integral_mono (center_data hf x).integrable (center_data hg x).integrable (fun y => he _)
  have h₂ := obs_bound μ x (f := fun y => g y - f y) (C := C)
    (fun y => by rw [abs_of_nonneg (sub_nonneg.mpr (he y))]; exact hb y)
  rw [obs_sub μ x hg hf,abs_of_nonneg (sub_nonneg.mpr h₁)] at h₂
  have h₃ : Z μ x g ≤ Z μ x f := exp_le_exp.mpr (neg_le_neg h₁)
  rw [abs_of_nonpos (sub_nonpos.mpr h₃),neg_sub]
  apply le_trans _ h₂
  have h₄ : Z μ x g = exp (-(obs μ x g - obs μ x f)) * Z μ x f := by
    rw [Z,Z,← exp_add]; congr 1; ring
  rw [h₄,← one_sub_mul]
  have hh := small_exp (sub_nonneg.mpr h₁)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h₁)))) (Z_bd μ x hf).2).trans hh.2

lemma signed_obs (μ : State) (x) (hf : Data f) (hg : Data g) (hp : 0 ≤ c)
    (hb : ∀ y, |f y - c*g y| ≤ C) :
    |obs μ x f - c * obs μ x g| ≤ C * mass μ := by
  rw [← obs_scale,← obs_sub μ x hf (hg.scale hp)]
  exact obs_bound _ _ hb

lemma transfer_score {u v m n A B : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hn : n ∈ Icc (0:ℝ) B) (h : |m-n| ≤ C) (h' : |u-v| ≤ A) :
    |u*m - v*n| ≤ C + A*B := by
  rw [show u*m-v*n = u*(m-n)+(u-v)*n by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg hn.1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h)
    (mul_le_mul h' hn.2 hn.1 ((abs_nonneg _).trans h'))

namespace Model
variable (M : Model a)

lemma score_cost (μ : State) (x) (H : Hit a ε δ) (hf : Data f) (hg : Data g)
    (ht : 1 ≤ T) (hc : c ∈ Icc (0:ℝ) 1)
    (h : ∀ y, |flow a ε δ (fun z => f z+g z) T y - c * flow a ε δ f T y| ≤ C)
    (h' : ∀ y, Y a (pulse a ε) (fun z => f z+g z) T y - Y a (pulse a ε) f T y ≤ D) :
    |score μ a ε δ T x (fun y => f y+g y) - c * score μ a ε δ T x f| ≤
      C * mass μ + D * mass μ * (M.edge * mass μ) := by
  have hp := zero_lt_one.trans_le ht
  have hd := (H.inputF hf).evolved hp
  have hd' := (H.inputF (hf.add hg)).evolved hp
  have hn := obs_nn μ x (H.flowdata hf hp)
  have hu := Z_bd μ x hd'
  rw [score,score,mul_left_comm c]
  refine transfer_score ⟨hu.1.le,hu.2⟩ ⟨mul_nonneg hc.1 hn,
    (mul_le_of_le_one_left hn hc.2).trans (M.integral_upper μ H ht x hf)⟩
    (signed_obs μ x (H.flowdata (hf.add hg) hp) (H.flowdata hf hp) hc.1 h)
    (Z_cost μ x hd hd' (fun y => ((H.inputF hf).add_bounds hg hp y).1) h')

def testC (μ : State) (R) :=
  (a+M.lateFee R)*M.edge*mass μ + M.responseC R*mass μ*(M.edge*mass μ)
lemma testC_pos (hμ : μ ≠ 0) (hR : 1 ≤ R) : 0 < M.testC μ R := by
  have hi := mass_pos hμ
  have he := M.edge_pos
  have ha := zero_lt_one.trans M.ha.1
  have hc := M.lateFee_pos hR
  have hb := M.response_pos hR
  unfold testC; positivity

lemma score_entrance (μ : State) (x) (H : Hit a ε δ) (hf : Data f) (J : Local a R L h g)
    (ht : 1 ≤ T) (hh : ε ≤ h) (hl : h ≤ 1) (hL : L ≤ 1) :
    |score μ a ε δ T x (fun y => f y+g y) - score μ a ε δ T x f| ≤
      M.testC μ R * L^(a-1) := by
  have hp := zero_lt_one.trans_le ht
  have h₁ := zero_lt_one.trans M.ha.1
  have hc := M.lateFee_pos J.hR
  have hJ := J.hL
  have h₂ (y) : |flow a ε δ (fun z => f z+g z) T y - 1 * flow a ε δ f T y| ≤
      (a+M.lateFee R)*L^(a-1)*M.edge := by
    rw [one_mul,abs_of_nonpos (sub_nonpos.mpr (H.mono hf J.hg hp y)),neg_sub]
    apply (M.through H hf J hh (hl.trans ht) y).trans
    exact mul_le_mul_of_nonneg_left ((M.wide_upper H hf (H.small.2.trans ht) _).trans
      (mul_le_of_le_one_right M.edge_pos.le (wide_bound M.ha ht _))) (by positivity)
  have h₃ (y) := M.response_end H.small.1 hh hl le_rfl hf J ht y
  have h₄ : L ≤ L^(a-1) := by
    rcases hJ.eq_or_lt with e|e
    · rw [← e]; exact rpow_nonneg le_rfl _
    · simpa using rpow_le_rpow_of_exponent_ge e hL (show a-1 ≤ 1 by linarith [M.ha.2])
  have hh' (y) : Y a (pulse a ε) (fun z => f z+g z) T y - Y a (pulse a ε) f T y ≤
      M.responseC R*L^(a-1) := by
    apply (h₃ y).trans
    rw [div_one]
    exact (mul_le_of_le_one_right (mul_nonneg (M.response_pos J.hR).le hJ)
      (rpow_le_one J.hh.le hl (omega_bounds M.ha).1.le)).trans
        (mul_le_mul_of_nonneg_left h₄ (M.response_pos J.hR).le)
  have he := M.score_cost μ x H hf J.hg ht ⟨zero_le_one,le_rfl⟩ h₂ hh'
  rw [one_mul] at he
  exact he.trans (le_of_eq (by unfold testC; ring))

include M in
lemma score_rank (hμ : μ ≠ 0) (hR : 1 ≤ R) :
    ∃ B > 0, ∀ {ε δ h l f}, Hit a ε δ → ε ≤ h → h ≤ l → l ≤ 1 → Local a R 1 h f →
      ∃ c ∈ Icc (0:ℝ) 1, ∀ T ≥ 1, ∀ x, ∀ g, Local a R 1 l g →
        |score μ a ε δ T x (fun y => g y+f y) - c*score μ a ε δ T x g| ≤ B*(h/l)^omega a := by
  obtain ⟨C,hC,h⟩ := M.rank hR
  have hm := mass_pos hμ
  have he := M.edge_pos
  have hb := M.response_pos hR
  refine ⟨C*mass μ + M.responseC R*mass μ*(M.edge*mass μ),by positivity,?_⟩
  intro ε δ h₁ h₂ f H hh hl hl' J
  obtain ⟨c,hc,hc'⟩ := h H hh hl J
  refine ⟨c,hc,?_⟩
  intro T ht x g J'
  have h₁' (y) : |flow a ε δ (fun z => g z+f z) T y - c*flow a ε δ g T y| ≤
      C*(h₁/h₂)^omega a := by
    rw [show (fun z => g z+f z) = (fun z => f z+g z) by ext; ring]
    have hp := J.hh
    have hq := J'.hh
    exact (hc' T (hl'.trans ht) g J' y).trans (mul_le_of_le_one_right (by positivity)
      (wide_bound M.ha ht _))
  refine (M.score_cost μ x H J'.hg J.hg ht hc h₁'
    (M.response_end H.small.1 hh hl hl' J'.hg J ht)).trans (le_of_eq ?_)
  ring

end Model
end StableHeat.Mix
