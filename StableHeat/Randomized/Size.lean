import StableHeat.Randomized.Law

/-! Uniform lower and upper mass differences on both halves of the full quantile range. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
open SPDE.Dynkin (root root_nonneg)
variable {v : ℝ}

/-- Split each half once more to obtain a uniform lower gap. -/
def fullGap (a : ℝ) := min (gap a) ((mid a)^(-a)⁻¹ - (mid a + half a/2)^(-a)⁻¹)

lemma fullGap_pos (ha : 0 < a) : 0 < fullGap a := by
  refine lt_min (gap_pos ha) (sub_pos.mpr ?_)
  exact rpow_lt_rpow_of_neg (mid_pos ha)
    (lt_add_of_pos_right _ (div_pos (half_pos ha) two_pos))
    (show (-a)⁻¹ < 0 by rw [inv_neg]; exact neg_neg_of_pos (inv_pos.mpr ha))

lemma offset_mem (ha : 0 < a) (hz : z ∈ fullBand a j) :
    offset a (radius a j) z ∈ Ioc 0 (half a) := by
  obtain ⟨v,hv,rfl|rfl⟩ := cases_full ha hz
  · rw [offset,up_chart ha hv.1,ite_eq_left
      (show left a + v ≤ mid a from add_le_add le_rfl hv.2),add_sub_cancel_left]
    exact hv
  rw [offset,down_chart ha hv.1,ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
    add_sub_cancel_left]; exact hv

lemma sizes (ha : 0 < a) (hz : z ∈ fullBand a j) :
    radius a j ≤ low a j z ∧ high a j z ≤ 2*radius a j ∧
      fullGap a*radius a j ≤ high a j z - low a j z := by
  have hv := offset_mem ha hz
  have hZ := radius_pos a j
  have hm := mid_pos ha
  have hp := half_pos ha
  refine ⟨?_,?_,?_⟩
  · have hh := quant_anti ha hZ (add_pos hm hv.1)
      (show mid a + offset a (radius a j) z ≤ 1 by linarith [half_end a,hv.2])
    rwa [quant,one_rpow,mul_one] at hh
  · have hh := quant_anti ha hZ (left_pos a)
      (le_add_of_nonneg_right hv.1.le)
    rw [quant,quant,left,rpow_rpow_inv two_pos.le (neg_ne_zero.mpr ha.ne'),mul_comm (radius a j) 2] at hh
    exact hh
  rcases le_total (offset a (radius a j) z) (half a/2) with hb|hb
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le) (le_trans ?_ (sub_le_sub
      (quant_anti ha hZ (add_pos (left_pos a) hv.1)
        (show left a + offset a (radius a j) z ≤ top a from add_le_add le_rfl hb))
      (quant_anti ha hZ hm (le_add_of_nonneg_right hv.1.le))))
    unfold quant gap; exact le_of_eq (by ring)
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hZ.le) (le_trans ?_ (sub_le_sub
    (quant_anti ha hZ (add_pos (left_pos a) hv.1)
      (show left a + offset a (radius a j) z ≤ mid a from add_le_add le_rfl hv.2))
    (quant_anti ha hZ (add_pos hm (div_pos hp two_pos)) (add_le_add le_rfl hb))))
  rw [quant,quant]
  exact le_of_eq (by ring)

def lowerJump (a : ℝ) (H : Bounds) := small a H * fullGap a
lemma lowerJump_pos (ha : 0 < a) (H) : 0 < lowerJump a H :=
  mul_pos (small_pos ..) (fullGap_pos ha)

lemma injection_bounds (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : d ∈ Ioc 0 (small a H*weight a j)) (hv : 0 ≤ v)
    (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂) (hz : z ∈ fullBand a j) :
    injection a d j v z = root a v * (high a j z - low a j z) ∧
    injection a d j v z ∈ Icc (lowerJump a H*weight a j) (major a H*weight a j) ∧
    Cut.J a d v (low a j z) ≤ major a H * weight a j := by
  have ha' := zero_lt_one.trans ha.1
  have ⟨h₁,h₂,h₃⟩ := sizes ha' hz
  have hr := (root_range ha hv hh).1
  have hn := root_nonneg a hv
  have hg := fullGap_pos ha'
  have hle := sub_nonneg.mp ((mul_pos hg (radius_pos a j)).le.trans h₃)
  have he := hd.2.trans (hr.trans (mul_le_mul_of_nonneg_left h₁ hn))
  have he' := he.trans (mul_le_mul_of_nonneg_left hle hn)
  have hu : injection a d j v z = root a v * (high a j z - low a j z) := by
    rw [injection,Cut.J,Cut.J,max_eq_left (sub_nonneg.mpr he'),max_eq_left (sub_nonneg.mpr he)]
    ring
  refine ⟨hu,⟨?_,(sub_le_self _ (Cut.J_nn ..)).trans (jump_cap ha hd.1.le hv hh h₂)⟩,
    jump_cap ha hd.1.le hv hh (hle.trans h₂)⟩
  rw [hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ hn)
  rw [lowerJump,mul_right_comm,mul_comm (fullGap a),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr hg.le

end Randomized
end StableHeat.Selection

