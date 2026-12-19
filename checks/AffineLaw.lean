import checks.ProductLaw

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

def mix (c d : ℝ) (X Y : Track Ω) (s : ℝ) (w : Ω) := c*X s w + d*Y s w
def mixFee (c d : ℝ) (D E : Fee Ω) (q : Ω × Mark) := c*D q + d*E q

lemma Trace.mix (hx : Trace Q ℱ T X X₀) (hy : Trace Q ℱ T Y Y₀) (c d : ℝ) :
    Trace Q ℱ T (Quadratic.mix c d X Y) (Quadratic.mix c d X₀ Y₀) :=
  hx.pair hy (f := fun x y => c*x+d*y) (by unfold Function.uncurry; fun_prop)

lemma Changes.mix (hx : Changes Q N T X X₀ J) (hy : Changes Q N T Y Y₀ K)
    (hx' : Earlier ℱ X₀) (hy' : Earlier ℱ Y₀) (c d : ℝ) :
    Changes Q N T (Quadratic.mix c d X Y) (Quadratic.mix c d X₀ Y₀) (mixFee c d J K) := by
  have he : mixFee c d J K = shift₂ (fun x y => c*x+d*y) X₀ Y₀ J K := by
    funext q
    unfold mixFee shift₂
    ring
  rw [he]
  exact hx.pair hy hx' hy' (f := fun x y => c*x+d*y) (by unfold Function.uncurry; fun_prop)

theorem Process.affine [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hx : Process Q N T ρ X X₀ D J) (hy : Process Q N T ρ Y Y₀ E K) (C₀ : Balance N Q T ρ) (c d : ℝ) :
    Process Q N T ρ (mix c d X Y) (mix c d X₀ Y₀) (mixFee c d D E) (mixFee c d J K) := by
  have he : Dominates Q 0 T 0 (err X Y (mix c d X Y) (flat c) (flat d)) (twoSquares X Y) := by
    refine ae_of_all _ fun w l r _ _ _ => ?_
    rw [zero_mul,abs_nonpos_iff]
    unfold err mix linear move flat
    ring
  have hb : Dominates Q 0 T (2*(|d|^2+|c|^2)) (sqEdge (mix c d X Y)) (twoSquares X Y) := by
    refine ae_of_all _ fun w l r _ _ _ => ?_
    have hu : move (mix c d X Y) w l r = d * move Y w l r + c * move X w l r := by
      unfold move mix
      ring
    unfold sqEdge twoSquares
    rw [abs_of_nonneg (sq_nonneg _),hu]
    exact mixed_square le_rfl le_rfl
  apply (chain_rule C₀ hx hy (hx.trace.mix hy.trace c d)
    (hx.points.mix hy.points hx.trace.past hy.trace.past c d)
    (trace_flat Q ℱ T c) (trace_flat Q ℱ T d) he hb).drift
  refine ae_of_all _ fun q => ?_
  unfold derived impulse diffMark mixFee pastValue flat
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.affine

