import checks.ConstantTrack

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

def timesTrack (X Y : Track Ω) (s : ℝ) (w : Ω) := X s w * Y s w

lemma Trace.mul (hx : Trace Q ℱ T X X₀) (hy : Trace Q ℱ T Y Y₀) :
    Trace Q ℱ T (timesTrack X Y) (timesTrack X₀ Y₀) :=
  hx.pair hy (f := fun x y => x*y) (continuous_fst.mul continuous_snd)

lemma mixed_square {x y h k A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    (x*k + y*h)^2 ≤ 2*(A^2+B^2)*(h^2+k^2) := by
  calc
    _ ≤ 2*((x*k)^2+(y*h)^2) := by nlinarith [sq_nonneg (x*k-y*h)]
    _ ≤ 2*(A^2*k^2+B^2*h^2) := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hy.trans (le_abs_self _))) (sq_nonneg _)))
        (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg h),
      mul_nonneg (sq_nonneg B) (sq_nonneg k)]

lemma mixed_err (Q : Measure Ω) (T : ℝ) (X Y : Track Ω) :
    Dominates Q 0 T 1 (err X Y (timesTrack X Y) Y X) (twoSquares X Y) := by
  refine ae_of_all _ fun w l r _ _ _ => ?_
  have he : err X Y (timesTrack X Y) Y X w l r = move X w l r * move Y w l r := by
    unfold err timesTrack linear move
    ring
  rw [he,one_mul]
  unfold twoSquares sqEdge
  have hh (x y : ℝ) : |x*y| ≤ x^2+y^2 := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  exact hh _ _

lemma mixed_control (hx : Trace Q ℱ T X X₀) (hy : Trace Q ℱ T Y Y₀) :
    ∃ B, Dominates Q 0 T B (sqEdge (timesTrack X Y)) (twoSquares X Y) := by
  obtain ⟨A,hA⟩ := hx.bound
  obtain ⟨B,hB⟩ := hy.bound
  refine ⟨2*(A^2+B^2),?_⟩
  filter_upwards [hA,hB] with w hw hw' l r hl hlr hr
  have he : move (timesTrack X Y) w l r =
      X r w * move Y w l r + Y l w * move X w l r := by unfold move timesTrack; ring
  unfold twoSquares sqEdge
  rw [abs_of_nonneg (sq_nonneg _),he]
  exact mixed_square (hw _ ⟨hl.trans hlr,hr⟩) (hw' _ ⟨hl,hlr.trans hr⟩)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.mul
#print axioms StableHeat.Growth.Sampling.Quadratic.mixed_err
#print axioms StableHeat.Growth.Sampling.Quadratic.mixed_control

