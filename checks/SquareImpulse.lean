import checks.SingleGenerator

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {μ : State} {φ ψ m : ℝ → ℝ}

def jumpSquare (b : ℝ) (z : ℝ) := (exp (-(b*z))-1)^2

lemma jump_square_int (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ B) :
    Integrable (jumpSquare B) (nu a) ∧
      (∫ z, jumpSquare B z ∂nu a) = ((2:ℝ)^a-2)*B^a := by
  have he : jumpSquare B =
      fun z => κ (2*B*z) - 2*κ (B*z) := by
    funext z
    rw [jumpSquare,κ,κ,show -(2*B*z) = -(B*z) + -(B*z) by ring,exp_add]
    ring
  have hi := Ito.κ_int ha (show 0 ≤ 2*B by positivity)
  have hj := (Ito.κ_int ha hb).const_mul 2
  rw [he]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_const_mul]
  simp only [κ,Levy.laplace ha hb,Levy.laplace ha (show 0 ≤ 2*B by positivity)]
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb,sub_mul]

lemma jump_space_int (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data φ) (hm : Represents μ m) :
    Integrable (fun q : ℝ × ℝ => jumpSquare (bg a φ m q.1) q.2) (marks a) ∧
    (∫ q, jumpSquare (bg a φ m q.1) q.2 ∂marks a) =
      ((2:ℝ)^a-2)*SPDE.eval μ (Growth.source a φ) := by
  have ha' := zero_lt_one.trans ha.1
  have hn y : 0 ≤ bg a φ m y := mul_nonneg (hf.nn y) (root_nonneg _ (hm.nn y))
  have hb : Measurable (bg a φ m) := hf.meas.mul (hm.meas.pow_const (1/a))
  have hme : Measurable (fun q : ℝ × ℝ => jumpSquare (bg a φ m q.1) q.2) :=
    ((((hb.comp measurable_fst).mul measurable_snd).neg.exp.sub_const 1).pow_const 2)
  have he y : (∫ z, jumpSquare (bg a φ m y) z ∂nu a) =
      ((2:ℝ)^a-2)*(m y * Growth.source a φ y) := by
    rw [(jump_square_int ha (hn y)).2,base_power ha' hf hm.slice]
  have hi : Integrable (fun q : ℝ × ℝ => jumpSquare (bg a φ m q.1) q.2) (marks a) := by
    rw [marks,integrable_prod_iff hme.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (jump_square_int ha (hn y)).1,?_⟩
    have hp y z : 0 ≤ jumpSquare (bg a φ m y) z := sq_nonneg _
    simp only [Real.norm_of_nonneg (hp _ _),he]
    exact (hm.slice.integral (power_data hf ha'.le).toBB).const_mul _
  refine ⟨hi,?_⟩
  rw [marks,integral_prod _ hi,hm.eval,pair]
  simp only [he,integral_const_mul]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.jump_square_int
#print axioms StableHeat.Growth.Sampling.Quadratic.jump_space_int

