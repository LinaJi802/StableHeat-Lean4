import checks.TrackMaps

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

def sqEdge (X : Track Ω) (w : Ω) (l r : ℝ) := (move X w l r)^2

def sqJump (X₀ : Track Ω) (J : Fee Ω) (q : Ω × Mark) :=
  (pastValue X₀ q + J q)^2 - (pastValue X₀ q)^2

lemma Trace.square (hx : Trace Q ℱ T X X₀) :
    Trace Q ℱ T (mainSquare X) (mainSquare X₀) :=
  hx.pair hx (f := fun x _ => x^2) (continuous_fst.pow 2)

lemma Changes.square (hj : Changes Q N T X X₀ J) (hx : Earlier ℱ X₀) :
    Changes Q N T (mainSquare X) (mainSquare X₀) (sqJump X₀ J) :=
  hj.pair hj hx hx (f := fun x _ => x^2) (measurable_fst.pow_const 2)

lemma Process.cost [SFinite Q] (h : Process Q N T ρ X X₀ D J) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (bracket ρ J) (roll Q a s t) :=
  h.energy.mono_measure (roll_le _ _ hs ht)

theorem Process.quadratic [IsFiniteMeasure Q] (h : Process Q N T ρ X X₀ D J)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hw : Weight ℱ Q s W) :
    Claim Q N W s t (sqEdge X) (fun q => J q^2) (bill Q a s t W (bracket ρ J)) := by
  have hi := h.trace.carry hs ht (h.mean.on_span hs ht)
  have h₁ := endpoints h.trace.square (h.points.square h.trace.past) hs hst ht hw
  have h₂ := linear_claim h.trace h.points h.mean h.trace hs hst ht hw
  have hc := h₁.sub (h₂.scale 2)
  have he : (fun w l r => move (mainSquare X) w l r - 2 * linear X X w l r) = sqEdge X := by
    funext w l r
    unfold sqEdge linear move mainSquare
    ring
  have hj : (fun q => sqJump X₀ J q - 2 * (pastValue X₀ q * J q)) =
      (fun q => J q ^ 2) := by
    funext q
    unfold sqJump
    ring
  rw [he,hj,h.square.law _ _ hs hst ht _ hw] at hc
  unfold secondBill at hc
  rw [bill_add hw (hi.const_mul 2) (h.cost hs ht),bill_scale,add_sub_cancel_left] at hc
  exact hc

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.square
#print axioms StableHeat.Growth.Sampling.Quadratic.Changes.square
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.quadratic

