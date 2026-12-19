import checks.GridBills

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

def linear (L X : Track Ω) (w : Ω) (s t : ℝ) := L s w * move X w s t

lemma linear_cells [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (hd : Mean Q ℱ a T X D) (hl : Trace Q ℱ T L L₀)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) (n : ℕ) :
    Integrable (aggregate W (linear L X) n s t) Q ∧
    (∫ w, aggregate W (linear L X) n s t w ∂Q) = gridBill Q a s t W L D n := by
  induction n generalizing s t with
  | zero =>
    have hu := hw.mul (hl.weight ⟨hs,hst.trans ht⟩)
    have he : aggregate W (linear L X) 0 s t =
        fun w => W w * L s w * move X w s t := by
      funext w
      simp only [aggregate,split_zero,linear,mul_assoc]
    rw [he]
    refine ⟨hu.prod_int (move_int hx hs hst ht),(hd.law s t hs hst ht _ hu).trans ?_⟩
    unfold gridBill bill
    simp only [gridWeight,cell,mul_assoc]
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hu := ih hs h₁ (h₂.trans ht) hw
    have hv := ih (hs.trans h₁) h₂ ht (hw.later h₁)
    rw [grid_split hl hs hst ht hw (hd.on_span hs ht)]
    exact ⟨hu.1.add hv.1,(integral_add hu.1 hv.1).trans (congrArg₂ (·+·) hu.2 hv.2)⟩

theorem linear_claim [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (hj : Changes Q N T X X₀ J) (hd : Mean Q ℱ a T X D) (hl : Trace Q ℱ T L L₀)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) :
    Claim Q N W s t (linear L X) (fun q => pastValue L₀ q * J q)
      (bill Q a s t W (fun q => pastValue L₀ q * D q)) := by
  have hv := endpoints hx hj hs hst ht hw
  have hh := linear_cells hx hd hl hs hst ht hw
  refine ⟨hl.past.mark.mul hj.mark,?_,fun n => (hh n).1,?_⟩
  · filter_upwards [hv.jumps,hl.left] with w hw hu p hp hn
    exact ((hu _ (Ioc_subset_Ioc hs ht hp)).comp (cell_before hp)).mul (hw p hp hn)
  exact (grid_limit hl hs hst ht hw (hd.on_span hs ht)).congr'
    (Eventually.of_forall fun n => (hh n).2.symm)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.linear_cells
#print axioms StableHeat.Growth.Sampling.Quadratic.linear_claim
