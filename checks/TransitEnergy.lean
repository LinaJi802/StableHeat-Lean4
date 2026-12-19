import checks.DensityOnClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

def expSpeed (a : ℝ) (X : Path Ω) (f d : Surface) (q : Ω × ℝ) :=
  gen a (f q.2) (d q.2) (preState X (q.2,q.1))
def squareSpeed (a : ℝ) (X : Path Ω) (f d : Surface) (q : Ω × ℝ) :=
  genSq a (f q.2) (d q.2) (preState X (q.2,q.1))
def expFee (a : ℝ) (X : Path Ω) (f d : Surface) :=
  allocate (expSpeed a X f d)

lemma Transit.energy [IsProbabilityMeasure P] (hf : Transit T f d)
    (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    ∀ᵐ q ∂clock P 0 T, Integrable (fun y => panel (expJump a X f ξ) q y ^ 2) (marks a) ∧
      (∫ y, panel (expJump a X f ξ) q y ^ 2 ∂marks a) =
        squareSpeed a X f d q - 2 * (previousExp X f q.2 q.1 * expSpeed a X f d q) := by
  filter_upwards [clock_time P 0 T, clock_represents H ha ht] with q hq hrep
  have he : (fun y => panel (expJump a X f ξ) q y ^ 2) = fun y =>
      previousExp X f q.2 q.1 ^ 2 * jumpSquare (bg a (f q.2) (ξ q.2 q.1) y.1) y.2 := by
    funext y
    exact mul_pow _ _ _
  rw [he]
  obtain ⟨hi,hv⟩ := jump_space_int ha (hf.data (Ioc_subset_Icc_self hq)) hrep
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv,squareSpeed,expSpeed,previousExp,genSq,gen]
  ring

lemma Transit.fee (hf : Transit T f d) (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) :
    MarkReal ℱ (expFee a X f d) := by
  apply allocate_mark (X₀ := fun s w => gen a (f s) (d s) (preState X (s,w)))
  let _ := pred ℱ
  have hm : Measurable (Function.uncurry (fun s => Growth.source a (f s))) :=
    hf.meas.pow_const a
  exact Measurable.mul (earlier_exp H ha hf.meas)
    (Measurable.sub (earlier_eval H ha hm) (earlier_eval H ha hf.term))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.energy
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.fee

