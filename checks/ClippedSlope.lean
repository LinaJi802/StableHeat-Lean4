import checks.RatioTrace

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

variable (S : Shield Q ℱ T τ X X₀ δ)
include M S

local notation "Xᶜ" => held T τ X
local notation "Yᶜ" => held T τ Y
local notation "Xᵖ" => heldAt T τ X X₀
local notation "Yᵖ" => heldAt T τ Y Y₀
local notation "Uᶜ" => ratioLog Xᶜ Yᶜ
local notation "Uᵖ" => ratioLog Xᵖ Yᵖ

def relJump (E : Fee Ω) (q : Ω × Mark) := log (1+E q)

def slope (δ c : ℝ) (X : Track Ω) (r : ℝ) (w : Ω) := c / (max δ (X r w))

omit M S in
lemma Trace.slope (h : Trace Q ℱ T X X₀) (hd : 0 < δ) (c : ℝ) :
    Trace Q ℱ T (slope δ c X) (slope δ c X₀) := by
  apply h.pair h (f := fun x _ => c / max δ x)
  exact continuous_const.div (continuous_const.max continuous_fst)
    (fun x => (hd.trans_le (le_max_left ..)).ne')

omit M S in
lemma rel_mark (hm : MarkReal ℱ E) : MarkReal ℱ (relJump E) :=
  hm.unary (f := fun x => log (1+x)) (by fun_prop)

lemma GapModel.ratio_changes : Changes Q N T Uᶜ Uᵖ (paidUntil τ (relJump E)) := by
  refine ⟨S.cut.mark (rel_mark M.mark),?_⟩
  filter_upwards [M.ratio_jump] with w hh p hp hn
  rcases lt_or_ge (τ w) p.1 with h|h
  · simp [ratioLog,held,heldAt,paidUntil,h,h.not_ge]
  simpa only [held,ratioLog,heldAt,paidUntil,relJump,ite_eq_right h.not_gt,ite_eq_left h] using
    hh p hp hn

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.slope
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_changes

