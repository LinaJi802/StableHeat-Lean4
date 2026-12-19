import StableHeat.Band.Window

/-! Pathwise properties of the quantile involution on the selected band. -/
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


def up (a : ℝ) (j : ℕ) (v : ℝ) := quant a (radius a j) (left a + v)
def down (a : ℝ) (j : ℕ) (v : ℝ) := quant a (radius a j) (mid a + v)
lemma first_half (ha : 0 < a) (hl : Lambda a < 1) (hv : v ∈ Ioc 0 (width a j)) :
    left a + v ≤ mid a := by unfold mid; linarith [hv.2,width_le ha hl j,half_pos ha]
lemma up_chart (ha : 0 < a) (hv : 0 < v) (j) :
    chart a (radius a j) (up a j v) = left a + v :=
  chart_quant ha (radius_pos ..) (add_pos (left_pos _) hv)
lemma down_chart (ha : 0 < a) (hv : 0 < v) (j) :
    chart a (radius a j) (down a j v) = mid a + v :=
  chart_quant ha (radius_pos ..) (add_pos (mid_pos ha) hv)
lemma up_mem (ha : 0 < a) (hv : v ∈ Ioc 0 (width a j)) : up a j v ∈ band a j := by
  refine .inl ⟨quant_pos a (radius_pos ..) (add_pos (left_pos _) hv.1),?_⟩
  rw [up_chart ha hv.1]
  exact ⟨lt_add_of_pos_right _ hv.1,add_le_add le_rfl hv.2⟩
lemma down_mem (ha : 0 < a) (hv : v ∈ Ioc 0 (width a j)) : down a j v ∈ band a j := by
  refine .inr ⟨quant_pos a (radius_pos ..) (add_pos (mid_pos ha) hv.1),?_⟩
  rw [down_chart ha hv.1]
  exact ⟨lt_add_of_pos_right _ hv.1,add_le_add le_rfl hv.2⟩
lemma band_cases (ha : 0 < a) (hz : z ∈ band a j) :
    ∃ v ∈ Ioc 0 (width a j), z = up a j v ∨ z = down a j v := by
  rcases hz with ⟨hz,h₁,h₂⟩|⟨hz,h₁,h₂⟩
  · refine ⟨chart a (radius a j) z - left a,⟨sub_pos.mpr h₁,by linarith⟩,.inl ?_⟩
    rw [up,add_sub_cancel,quant_chart ha (radius_pos ..) hz]
  · refine ⟨chart a (radius a j) z - mid a,⟨sub_pos.mpr h₁,by linarith⟩,.inr ?_⟩
    rw [down,add_sub_cancel,quant_chart ha (radius_pos ..) hz]

lemma flip_up (ha : 0 < a) (hl : Lambda a < 1) (hv : v ∈ Ioc 0 (width a j)) :
    flip a j (up a j v) = down a j v := by
  rw [flip,up_chart ha hv.1,ite_eq_left (first_half ha hl hv),low,offset,up_chart ha hv.1,
    ite_eq_left (first_half ha hl hv),add_sub_cancel_left]; rfl
lemma flip_down (ha : 0 < a) (hv : v ∈ Ioc 0 (width a j)) :
    flip a j (down a j v) = up a j v := by
  have h := not_le.mpr (lt_add_of_pos_right (mid a) hv.1)
  rw [flip,down_chart ha hv.1,ite_eq_right h,high,offset,down_chart ha hv.1,
    ite_eq_right h,add_sub_cancel_left]; rfl

lemma flip_pair (ha : 0 < a) (hl : Lambda a < 1) (hz : z ∈ band a j) :
    flip a j z ∈ band a j ∧ flip a j (flip a j z) = z ∧
      high a j (flip a j z) = high a j z ∧ low a j (flip a j z) = low a j z ∧
      (z = high a j z ∧ flip a j z = low a j z ∨ z = low a j z ∧ flip a j z = high a j z) := by
  obtain ⟨v,hv,rfl|rfl⟩ := band_cases ha hz
  · rw [flip_up ha hl hv,flip_down ha hv]
    refine ⟨down_mem ha hv,rfl,?_⟩
    simp only [high,low,offset,up_chart ha hv.1,down_chart ha hv.1,
      ite_eq_left (first_half ha hl hv),ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
      add_sub_cancel_left]
    exact ⟨trivial,trivial,.inl ⟨rfl,rfl⟩⟩
  rw [flip_down ha hv,flip_up ha hl hv]
  refine ⟨up_mem ha hv,rfl,?_⟩
  simp only [high,low,offset,up_chart ha hv.1,down_chart ha hv.1,
    ite_eq_left (first_half ha hl hv),ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
    add_sub_cancel_left]
  exact ⟨trivial,trivial,.inr ⟨rfl,rfl⟩⟩

end StableHeat.Selection

