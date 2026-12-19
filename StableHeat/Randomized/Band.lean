import StableHeat.Packing

/-! The full mark band for independent thinning and the half-period interchange of its two quantiles. -/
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
variable {Z θ v : ℝ} {F : ℝ → ℝ≥0∞}

/-- All quantile levels in both halves of the band. The interval is half-open. -/
def fullBand (a : ℝ) (j : ℕ) :=
  window a (radius a j) (left a) (half a) ∪ window a (radius a j) (mid a) (half a)

lemma full_meas (a j) : MeasurableSet (fullBand a j) := (mwindow ..).union (mwindow ..)
lemma up_mem (ha : 0 < a) (hv : v ∈ Ioc 0 (half a)) : up a j v ∈ fullBand a j := by
  refine .inl ⟨quant_pos a (radius_pos ..) (add_pos (left_pos _) hv.1),?_⟩
  rw [up_chart ha hv.1]
  exact ⟨lt_add_of_pos_right _ hv.1,add_le_add le_rfl hv.2⟩
lemma down_mem (ha : 0 < a) (hv : v ∈ Ioc 0 (half a)) : down a j v ∈ fullBand a j := by
  refine .inr ⟨quant_pos a (radius_pos ..) (add_pos (mid_pos ha) hv.1),?_⟩
  rw [down_chart ha hv.1]
  exact ⟨lt_add_of_pos_right _ hv.1,add_le_add le_rfl hv.2⟩
lemma cases_full (ha : 0 < a) (hz : z ∈ fullBand a j) :
    ∃ v ∈ Ioc 0 (half a), z = up a j v ∨ z = down a j v := by
  rcases hz with ⟨hz,h₁,h₂⟩|⟨hz,h₁,h₂⟩
  · refine ⟨chart a (radius a j) z - left a,⟨sub_pos.mpr h₁,by linarith⟩,.inl ?_⟩
    rw [up,add_sub_cancel,quant_chart ha (radius_pos ..) hz]
  · refine ⟨chart a (radius a j) z - mid a,⟨sub_pos.mpr h₁,by linarith⟩,.inr ?_⟩
    rw [down,add_sub_cancel,quant_chart ha (radius_pos ..) hz]

lemma flip_up (ha : 0 < a) (hv : v ∈ Ioc 0 (half a)) :
    flip a j (up a j v) = down a j v := by
  rw [flip,up_chart ha hv.1,ite_eq_left (show left a + v ≤ mid a from add_le_add le_rfl hv.2),low,offset,up_chart ha hv.1,
    ite_eq_left (show left a + v ≤ mid a from add_le_add le_rfl hv.2),add_sub_cancel_left]; rfl
lemma flip_down (ha : 0 < a) (hv : v ∈ Ioc 0 (half a)) :
    flip a j (down a j v) = up a j v := by
  have h := not_le.mpr (lt_add_of_pos_right (mid a) hv.1)
  rw [flip,down_chart ha hv.1,ite_eq_right h,high,offset,down_chart ha hv.1,
    ite_eq_right h,add_sub_cancel_left]; rfl

lemma flip_pair (ha : 0 < a) (hz : z ∈ fullBand a j) :
    flip a j z ∈ fullBand a j ∧ flip a j (flip a j z) = z ∧
      high a j (flip a j z) = high a j z ∧ low a j (flip a j z) = low a j z ∧
      (z = high a j z ∧ flip a j z = low a j z ∨ z = low a j z ∧ flip a j z = high a j z) := by
  obtain ⟨v,hv,rfl|rfl⟩ := cases_full ha hz
  · rw [flip_up ha hv,flip_down ha hv]
    refine ⟨down_mem ha hv,rfl,?_⟩
    simp only [high,low,offset,up_chart ha hv.1,down_chart ha hv.1,
      ite_eq_left (show left a + v ≤ mid a from add_le_add le_rfl hv.2),ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
      add_sub_cancel_left]
    exact ⟨trivial,trivial,.inl ⟨rfl,rfl⟩⟩
  rw [flip_down ha hv,flip_up ha hv]
  refine ⟨up_mem ha hv,rfl,?_⟩
  simp only [high,low,offset,up_chart ha hv.1,down_chart ha hv.1,
    ite_eq_left (show left a + v ≤ mid a from add_le_add le_rfl hv.2),ite_eq_right (not_le.mpr (lt_add_of_pos_right (mid a) hv.1)),
    add_sub_cancel_left]
  exact ⟨trivial,trivial,.inr ⟨rfl,rfl⟩⟩

end Randomized
end StableHeat.Selection

