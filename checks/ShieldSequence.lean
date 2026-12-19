import checks.Shield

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

def gapFloor (c : ℝ) (n : ℕ) := min c (1/((n:ℝ)+1))

lemma gapFloor_pos (h : 0 < c) (n : ℕ) : 0 < gapFloor c n := by
  unfold gapFloor
  positivity

lemma gapFloor_small (c : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, gapFloor c n ≤ δ := by
  have hn : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hn.eventually (gt_mem_nhds hd)] with n h
  exact (min_le_right _ _).trans (le_of_lt h)

include M

lemma GapModel.shield (hs : Cutoff ℱ T σ) (hc : 0 < c)
    (hi : ∀ᵐ w ∂Q, c ≤ X 0 w) (n : ℕ) :
    Shield Q ℱ T (protect T (gapFloor c n) σ X) X X₀ (gapFloor c n) := by
  let _ := N.usual
  exact protect_shield hs (gapFloor_pos hc n)
    (hi.mono fun _ hw => (min_le_left ..).trans hw) M.gap.trace

lemma GapModel.exhaust (hs : Cutoff ℱ T σ) (c : ℝ) :
    ∀ᵐ w ∂Q, ∀ᶠ n in atTop, protect T (gapFloor c n) σ X w = σ w := by
  filter_upwards [M.bound] with w hw
  obtain ⟨δ,hd,hb⟩ := hw
  filter_upwards [gapFloor_small c hd] with n hn
  apply min_eq_left
  apply le_csInf (show (guardSet T (gapFloor c n) X w).Nonempty from ⟨T,Or.inl rfl⟩)
  rintro r (rfl|⟨_,_,hr,hx⟩)
  · exact (hs.range w).2
  exact (hx.not_ge (hn.trans (hb _ hr).1)).elim

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.shield
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.exhaust

