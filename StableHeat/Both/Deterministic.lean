import StableHeat.Both.Lower

/-! The deterministic part of Lemma 2.9. A single error term covers the
three exceptional regions. Its coefficient may be chosen arbitrarily. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric
open scoped ENNReal
variable {a K ε : ℝ} {f g : ℝ → ℝ}

def exponent (a : ℝ) := (2-a)/2
lemma exponent_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < exponent a := half_pos (sub_pos.mpr ha.2)
lemma split_power (ha : a ∈ Ioo (1:ℝ) 2) {x : ℝ} (hx : 0 ≤ x) :
    x^(2-a) = x^exponent a*x^exponent a := by
  rw [← rpow_add_of_nonneg hx (exponent_pos ha).le (exponent_pos ha).le,exponent,add_halves]

def err (a : ℝ) (f g : ℝ → ℝ) := sum f g^exponent a + wide f g

theorem control (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hK : 0 < K) (hε : 0 < ε) :
    ∃ C > 0, ∀ f g, Slice f → Slice g → sum f g ≤ K →
      ENNReal.ofReal (Wj a f g) ≤ ENNReal.ofReal (ε*err a f g) + ENNReal.ofReal C*H E f g := by
  have hd := exponent_pos ha
  have hc := cap_pos a
  let b := (ε/(4*cap a))^(1/exponent a)
  have hb : 0 < b := by unfold b; positivity
  have be : 4*cap a*b^exponent a = ε := by
    unfold b
    rw [← rpow_mul (by positivity),div_mul_cancel₀ _ hd.ne',rpow_one,
      mul_div_cancel₀ _ (by positivity)]
  let R := (4*cap a*K^(2-a))/ε
  let η := min 1 (ε/(cap a*K^exponent a))
  have he : 0 < η := by unfold η; positivity
  have he' : η * (cap a*K^exponent a) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,h⟩ := far_control ha E hb R he (min_le_left _ _)
  refine ⟨C,hC,fun f g hf hg hk => ?_⟩
  have hp := sum_nn hf hg
  have hm := min_nn hf hg
  have hs := rpow_nonneg hp (exponent a)
  have hw := wide_nn hf hg
  have hl : ε * sum f g ^ exponent a ≤ ε*err a f g :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) hε.le
  rcases le_total (minor f g) b with hb'|hb'
  · apply le_add_right
    apply ENNReal.ofReal_le_ofReal
    refine (Wj_minor ha hf hg).trans (le_trans ?_ hl)
    rw [split_power ha hm,← mul_assoc,← be]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hm hb' hd.le) (by positivity))
      (rpow_le_rpow hm (min_le hf hg) hd.le) (by positivity) (by positivity)
  rcases le_total R (wide f g) with hr|hr
  · apply le_add_right
    apply ENNReal.ofReal_le_ofReal
    refine (Wj_minor ha hf hg).trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow hm ((min_le hf hg).trans hk) (sub_nonneg.mpr ha.2.le)) (by positivity)).trans ?_)
    rw [mul_comm ε]
    exact ((div_le_iff₀ hε).mp hr).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hs) hε.le)
  refine (ENNReal.ofReal_le_ofReal (Wj_bound ha hf hg he.le hb (hb'.trans (min_le hf hg)))).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) (h f g hf hg hb' hr)))
  rw [split_power ha hp,← mul_assoc,mul_assoc η]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp hk hd.le) hc.le) he.le).trans he') hs).trans hl

end StableHeat.Both
