import checks.ConeProcess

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

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace

def priorG (X Y : Path Ω) (a z h t x s : ℝ) (w : Ω) :=
  Laplace.score a z (t+h) x s (preState X (s,w)) (preState Y (s,w))

def gapJump (a : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (z h t x : ℝ) :=
  mixFee z⁻¹ (-z⁻¹) (expJump a Y (cone a (t+h) x) ξ') (expJump a X (cone a (t+h) x) ξ)

lemma gap_process (H : Twin N μ η X Y ξ ξ') (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (z x : ℝ) :
    Process P N t 1 (Laplace.G X Y a z h t x) (priorG X Y a z h t x) 0
      (gapJump a X Y ξ ξ' z h t x) := by
  have hu := (cone_process H.ha hh (H.low.shrink ht.2) ht.1 x).affine
    (cone_process H.ha hh (H.high.shrink ht.2) ht.1 x) (first_balance N ht.1)
      z⁻¹ (-z⁻¹)
  have hv : mixFee z⁻¹ (-z⁻¹) (0 : Fee Ω) 0 = 0 := by
    funext q
    simp [mixFee]
  have hw : mix z⁻¹ (-z⁻¹) (currentExp Y (cone a (t+h) x)) (currentExp X (cone a (t+h) x)) =
      Laplace.G X Y a z h t x := by
    funext s w
    unfold mix currentExp Laplace.G Laplace.score
    ring
  have he : mix z⁻¹ (-z⁻¹) (previousExp Y (cone a (t+h) x)) (previousExp X (cone a (t+h) x)) =
      priorG X Y a z h t x := by
    funext s w
    unfold mix previousExp priorG Laplace.score
    ring
  rw [hv,hw,he] at hu
  exact hu

omit m [IsProbabilityMeasure P] in
lemma G_div (X Y : Path Ω) (a z h t x B s : ℝ) (w : Ω) :
    G X Y a (z*B) h t x s w = G X Y a z h t x s w/B := by
  unfold Laplace.G Laplace.score
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.gap_process
#print axioms StableHeat.Growth.Sampling.Quadratic.G_div

