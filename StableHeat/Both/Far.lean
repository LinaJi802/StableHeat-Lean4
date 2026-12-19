import StableHeat.Both.Kernels
import StableHeat.Jump.Power

/-! The loss controls the part of the jump energy on which the two
pointwise densities differ by a fixed fraction of their sum. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE SPDE.Dynkin Geometric Heat
open scoped ENNReal
variable {a η C : ℝ} {f g : ℝ → ℝ}

def Separated (a η C : ℝ) := ∀ t s, 0 ≤ t → 0 ≤ s → t+s=1 → η ≤ |t-s| →
  ∀ u ≥ 0, ∀ v ≥ 0, ENNReal.ofReal C ≤ ∫⁻ r, ENNReal.ofReal (contrast a t s 1 u v r) ∂nu a

def far (a η : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  if η*(f y+g y) ≤ |f y-g y| then K 1 y^a*(f y+g y) else 0

lemma far_nn (a η) (hf : Slice f) (hg : Slice g) (y) : 0 ≤ far a η f g y := by
  unfold far; split
  · exact mul_nonneg (rpow_nonneg (K1_pos y).le _) (add_nonneg (hf.nn y) (hg.nn y))
  · exact le_rfl

lemma msquare (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hf : Slice f) (hg : Slice g) :
    Measurable (square E f g) := by
  have hF := (F_bb ha).meas
  have hG := (G_bb E).meas
  have hm {b : ℝ → ℝ} (hb : Slice b) : Measurable (jumpRatio E b) := by
    have hh := hb.meas
    unfold jumpRatio hit root
    fun_prop
  exact ((hm hf).sqrt.sub (hm hg).sqrt).pow_const _

lemma local_mark (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (h : Separated a η C)
    (hf : Slice f) (hg : Slice g) (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E))
    (y : ℝ) (hw : 0 < f y+g y) (hd : η*(f y+g y) ≤ |f y-g y|) :
    ENNReal.ofReal (F a y^a*(f y+g y)*C) ≤
      ∫⁻ l, ENNReal.ofReal (square E f g (y,l)) ∂nu a := by
  have hp := (spectral.1 a ha).positive y
  have ht : 0 < root a (f y+g y) := rpow_pos_of_pos hw _
  have he := h (f y/(f y+g y)) (g y/(f y+g y))
    (div_nonneg (hf.nn _) hw.le) (div_nonneg (hg.nn _) hw.le)
    (by rw [← add_div,div_self hw.ne']) (by
      rw [← sub_div,abs_div,abs_of_pos hw]; exact (le_div_iff₀ hw).mpr hd)
    (lin E f y (f y+g y)) (div_nonneg
      (mul_nonneg (G_pos _ _).le (root_nonneg _ (div_nonneg (hf.nn _) hw.le)))
      (mul_pos hp hf').le)
    (lin E g y (f y+g y)) (div_nonneg
      (mul_nonneg (G_pos _ _).le (root_nonneg _ (div_nonneg (hg.nn _) hw.le)))
      (mul_pos hp hg').le)
  have hm : Measurable (fun l => ENNReal.ofReal (square E f g (y,l))) :=
    ((msquare ha E hf hg).comp ((measurable_const (a := y)).prodMk measurable_id')).ennreal_ofReal
  rw [substitution (mul_pos hp ht) hm,mul_rpow hp.le ht.le,root_pow (zero_lt_one.trans ha.1) hw.le,
    ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg hp.le _) hw.le)]
  apply mul_le_mul_right
  refine he.trans_eq (lintegral_congr fun r => ?_)
  rw [square,one_wave ha E _ _ (hf.nn _) hw,one_wave ha E _ _ (hg.nn _) hw]
  rfl

lemma far_point (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hC : 0 ≤ C)
    (h : Separated a η C) (hf : Slice f) (hg : Slice g)
    (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E)) (y : ℝ) :
    ENNReal.ofReal (lowerF a^a*C*far a η f g y) ≤
      ∫⁻ l, ENNReal.ofReal (square E f g (y,l)) ∂nu a := by
  rcases (add_nonneg (hf.nn y) (hg.nn y)).eq_or_lt with hw|hw
  · simp [far,← hw]
  unfold far
  split
  next hd =>
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (local_mark ha E h hf hg hf' hg' y hw hd)
    have hh := rpow_le_rpow (mul_pos (lowerF_pos ha) (K1_pos y)).le (F_lower ha y)
      (zero_le_one.trans ha.1.le)
    rw [mul_rpow (lowerF_pos ha).le (K1_pos y).le] at hh
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh hw.le) hC)
  next => simp

end StableHeat.Both
