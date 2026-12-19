import StableHeat.Band.Size

/-! Quantitative mass injected at the switched point, including exact cancellation of the cutoff. -/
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
def injection (a d : ℝ) (j : ℕ) (v z : ℝ) :=
  Cut.J a d v (high a j z) - Cut.J a d v (low a j z)

lemma jump_cap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂)
    (hz : z ≤ 2*radius a j) : Cut.J a d v z ≤ major a H * weight a j := by
  have hp := (major_pos a H).le
  refine max_le ?_ (mul_nonneg hp (weight_pos ..).le)
  refine (sub_le_self _ hd).trans ((mul_le_mul_of_nonneg_left hz (root_nonneg a hv)).trans ?_)
  rw [mul_left_comm,major,mul_comm (root a H.c₂),mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_range ha hv hh).2 two_pos.le

lemma injection_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hd : d ∈ Ioc 0 (small a H*weight a j)) (hv : 0 ≤ v)
    (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂) (hz : z ∈ band a j) :
    injection a d j v z = root a v * (high a j z - low a j z) ∧
    injection a d j v z ∈ Icc (minor a H*weight a j) (major a H*weight a j) ∧
    Cut.J a d v (low a j z) ≤ major a H * weight a j := by
  have ha' := zero_lt_one.trans ha.1
  have ⟨h₁,h₂,h₃⟩ := sizes ha' hl hz
  have hr := (root_range ha hv hh).1
  have hn := root_nonneg a hv
  have hg := gap_pos ha'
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
  rw [minor,mul_right_comm,mul_comm (gap a),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr hg.le

lemma inject_pos (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hd : d ∈ Ioc 0 (small a H*weight a j)) (hv : 0 ≤ v)
    (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂) (hz : z ∈ band a j) :
    0 < injection a d j v z :=
  (mul_pos (minor_pos (zero_lt_one.trans ha.1) H) (weight_pos ..)).trans_le
    (injection_bounds ha hl hd hv hh hz).2.1.1

end StableHeat.Selection

