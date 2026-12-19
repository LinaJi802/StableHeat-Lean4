import checks.TerminalIntegral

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

omit m in
lemma pace_cut (τ : Ω → ℝ) (a : ℝ) (D : Fee Ω) (w : Ω) (s : ℝ) :
    pace a (paidUntil τ D) (w,s) = if s ≤ τ w then pace a D (w,s) else 0 := by
  by_cases h : s ≤ τ w <;> simp [pace,panel,paidUntil,h]

omit m in
lemma pace_bound (τ : Ω → ℝ) (a : ℝ) (D : Fee Ω) (w : Ω) (s : ℝ) :
    |pace a (paidUntil τ D) (w,s)| = if s ≤ τ w then |pace a D (w,s)| else 0 := by
  rw [pace_cut]
  split <;> simp

lemma integral_upto (h : Cutoff ℱ T τ) (w : Ω) (f : ℝ → ℝ) :
    (∫ s in Ioc (0:ℝ) T, if s ≤ τ w then f s else 0) =
      ∫ s in Ioc (0:ℝ) (τ w), f s := by
  change (∫ s in Ioc (0:ℝ) T, (Iic (τ w)).indicator f s) = _
  rw [setIntegral_indicator measurableSet_Iic]
  suffices he : Ioc (0:ℝ) T ∩ Iic (τ w) = Ioc (0:ℝ) (τ w) by rw [he]
  ext x
  simp only [mem_inter_iff,mem_Ioc,mem_Iic]
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hx.2.trans (h.range w).2⟩,hx.2⟩⟩

lemma debit_cut (h : Cutoff ℱ T τ) (a : ℝ) (D : Fee Ω) (w) :
    debit a T (paidUntil τ D) w = built (pace a D) (τ w) w := by
  unfold debit built
  simp_rw [pace_cut]
  exact integral_upto h w _

lemma net_cut (h : Cutoff ℱ T τ) (hx : Trace Q ℱ T X X₀) (a : ℝ) (D : Fee Ω) :
    net a T (held T τ X) (paidUntil τ D) =ᵐ[Q] fun w =>
      X (τ w) w - X 0 w - built (pace a D) (τ w) w := by
  filter_upwards [held_eq h hx] with w hw
  rw [net,move,hw,hw,debit_cut h,min_eq_right (h.range w).2,min_eq_left (h.range w).1]

lemma Mean.cut_center [IsFiniteMeasure Q] (h : Cutoff ℱ T τ)
    (hx : Trace Q ℱ T X X₀) (hd : Mean Q ℱ a T X D) :
    Centered Q (fun w => X (τ w) w - X 0 w - built (pace a D) (τ w) w) := by
  have hc := (Mean.stopped h hx hd).center (Trace.stopped h hx) h.time
  have he := net_cut h hx a D
  exact ⟨hc.int.congr he,(integral_congr_ae he.symm).trans hc.zero⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.pace_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.integral_upto
#print axioms StableHeat.Growth.Sampling.Quadratic.debit_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.net_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.cut_center

