import checks.BuiltProcess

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

def debit (a T : ℝ) (D : Fee Ω) : Ω → ℝ := built (pace a D) T

def net (a T : ℝ) (X : Track Ω) (D : Fee Ω) (w : Ω) :=
  move X w 0 T - debit a T D w

lemma debit_integral [SFinite Q] (hi : Integrable D (roll Q a 0 T)) :
    Integrable (debit a T D) Q ∧
      (∫ w, debit a T D w ∂Q) = ∫ q, D q ∂roll Q a 0 T := by
  obtain ⟨_,h,h'⟩ := pace_fubini hi
  exact ⟨h.integral_prod_left,((integral_prod _ h).symm.trans h'.symm)⟩

lemma Trace.spent [IsFiniteMeasure Q] (h : Trace Q ℱ T X X₀) (ht : 0 ≤ T) :
    Integrable (fun w => move X w 0 T) Q :=
  (h.weight ⟨ht,le_rfl⟩).int.sub (h.weight ⟨le_rfl,ht⟩).int

lemma Mean.center [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (h : Mean Q ℱ a T X D) (ht : 0 ≤ T) : Centered Q (net a T X D) := by
  have hi := debit_integral h.int
  refine ⟨(hx.spent ht).sub hi.1,?_⟩
  unfold net
  rw [integral_sub (hx.spent ht) hi.1,hi.2,sub_eq_zero]
  simpa only [value,bill,one_mul] using
    h.law 0 T le_rfl ht le_rfl _ (Weight.const ℱ Q 0 1)

theorem Process.free_norm [IsFiniteMeasure Q] (h : Process Q N T ρ X X₀ 0 J)
    (ht : 0 ≤ T) :
    IsometryAt Q (fun w => move X w 0 T) (debit a T (bracket ρ J)) := by
  have h₀ := h.trace.weight ⟨le_rfl,ht⟩
  have h₁ := h.trace.weight ⟨ht,le_rfl⟩
  have hi := debit_integral h.energy
  have hu : Integrable (fun w => X 0 w * move X w 0 T) Q :=
    (h.trace.spent ht).bdd_mul (c := h₀.bound.choose)
      h₀.meas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h₀.bound.choose_spec)
  have hzero : (∫ w, X 0 w * move X w 0 T ∂Q) = 0 := by
    simpa [value,bill] using h.mean.law 0 T le_rfl ht le_rfl _ h₀
  have he : (fun w => move X w 0 T ^ 2) = (fun w => move (mainSquare X) w 0 T -
      2 * (X 0 w * move X w 0 T)) := by
    funext w
    unfold move mainSquare
    ring
  have hs := h.trace.square.spent ht
  refine ⟨he.symm ▸ hs.sub (hu.const_mul 2),hi.1,?_⟩
  rw [he,integral_sub hs (hu.const_mul 2),integral_const_mul,hzero,mul_zero,sub_zero,hi.2]
  simpa [bill,value,secondBill] using
    h.square.law 0 T le_rfl ht le_rfl _ (Weight.const ℱ Q 0 1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.debit_integral
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.center
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.free_norm

