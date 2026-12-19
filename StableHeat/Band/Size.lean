import StableHeat.Band.Law

/-! Uniform separation of paired sizes and the parabolic scale of their jumps. -/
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

variable {Z θ v : ℝ} {F : ℝ → ℝ≥0∞}


open SPDE.Dynkin (root root_nonneg)
lemma offset_mem (ha : 0 < a) (hl : Lambda a < 1) (hz : z ∈ band a j) :
    offset a (radius a j) z ∈ Ioc 0 (width a j) := by
  obtain ⟨v,hv,rfl|rfl⟩ := band_cases ha hz
  · rw [offset,up_chart ha hv.1,ite_eq_left (first_half ha hl hv),add_sub_cancel_left]
    exact hv
  rw [offset,down_chart ha hv.1,ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
    add_sub_cancel_left]; exact hv

lemma quant_anti (ha : 0 < a) (hZ : 0 < Z) (hv : 0 < v) (hx : v ≤ x) :
    quant a Z x ≤ quant a Z v := by
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hv hx
    (by rw [inv_neg]; exact neg_nonpos.mpr (inv_pos.mpr ha).le)) hZ.le

lemma sizes (ha : 0 < a) (hl : Lambda a < 1) (hz : z ∈ band a j) :
    radius a j ≤ low a j z ∧ high a j z ≤ 2*radius a j ∧
      gap a*radius a j ≤ high a j z - low a j z := by
  have hv := offset_mem ha hl hz
  have hb := width_le ha hl j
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
  refine le_trans ?_ (sub_le_sub
    (quant_anti ha hZ (add_pos (left_pos a) hv.1)
      (show left a + offset a (radius a j) z ≤ top a by unfold top; linarith [hv.2]))
    (quant_anti ha hZ hm (le_add_of_nonneg_right hv.1.le)))
  unfold quant gap; exact le_of_eq (by ring)

lemma band_size (ha : 0 < a) (hl : Lambda a < 1) (hz : z ∈ band a j) :
    z ∈ Icc (radius a j) (2*radius a j) := by
  obtain ⟨h₁,h₂,h₃⟩ := sizes ha hl hz
  have h₄ := mul_pos (gap_pos ha) (radius_pos a j)
  rcases (flip_pair ha hl hz).2.2.2.2 with h|h <;> constructor <;> linarith [h.1]

lemma root_scale (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (j) :
    root a x * radius a j = root a (pulse a (grid j)*x) * weight a j := by
  have hg := grid_pos j
  have h := (scaling_identities (l := Lambda a) ha).2.2.2.1
  have ha' := zero_lt_one.trans ha.1
  rw [root,root,pulse,mul_rpow (rpow_nonneg hg.le _) hx,← rpow_mul hg.le,weight,
    mul_comm _ (x^_),mul_assoc,← rpow_add hg,radius,
    show -γ a * (1/a) + p₀ a = 3/(2*a) by rw [← h]; field_simp; ring]

def small (a : ℝ) (H : Bounds) := root a H.c₁
def minor (a : ℝ) (H : Bounds) := small a H * gap a
def major (a : ℝ) (H : Bounds) := root a H.c₂ * 2
lemma small_pos (a H) : 0 < small a H := rpow_pos_of_pos H.p₁ _
lemma minor_pos (ha : 0 < a) (H) : 0 < minor a H := mul_pos (small_pos ..) (gap_pos ha)
lemma major_pos (a H) : 0 < major a H := mul_pos (rpow_pos_of_pos H.p₂ _) two_pos

lemma root_range (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂) :
    root a v * radius a j ∈ Icc (small a H*weight a j) (root a H.c₂*weight a j) := by
  rw [root_scale ha hv]
  have hh' := zero_lt_one.trans ha.1
  constructor
  · exact mul_le_mul_of_nonneg_right (rpow_le_rpow H.p₁.le hh.1 (by positivity)) (weight_pos ..).le
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (H.p₁.le.trans hh.1) hh.2
    (by positivity)) (weight_pos ..).le

end StableHeat.Selection

