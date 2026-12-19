import checks.PerturbedInputs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}

lemma data_of_inputs (hi : Geometric.Inputs a f g) (t : ℝ) :
    Data (f t) ∧ Data (g t) :=
  ⟨⟨hi.fst.base.bb t,hi.fst.nn t⟩,⟨hi.snd.base.bb t,hi.snd.nn t⟩⟩

lemma sum_test_data (hi : Geometric.Inputs a f g) (hd : 0 ≤ δ) (t : ℝ) :
    Data (summed δ f g t) :=
  ⟨(inputs_sum hi hd).base.bb t,(inputs_sum hi hd).nn t⟩

lemma gen_remainder (ha : a ∈ Ioo (1:ℝ) 2) (hi : Geometric.Inputs a f g)
    (hd : 0 ≤ δ) (hb : ∀ r z, |g r z| ≤ B) (r : ℝ) (μ : State) :
    |gen a (summed δ f g r) (combined a δ f g r) μ| ≤ a*δ^a*B^a * mass μ := by
  have hp := (zero_lt_one.trans ha.1).le
  have hf := sum_test_data hi hd r
  have hg := (inputs_sum hi hd).term.bb r
  rw [gen,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (by
    rw [abs_of_nonneg (transform_nn _ _)]
    exact transform_le hf _)).trans
  have h := bound_eval μ (φ := fun z => (summed δ f g r z)^a - combined a δ f g r z)
    (B := a*δ^a*B^a) (fun z => by
      rw [abs_of_nonneg (perturb_remainder ha hi hd hb r z).1]
      exact (perturb_remainder ha hi hd hb r z).2)
  rw [SPDE.eval,integral_sub (hf.toBB.pow hp hf.nn).integrable hg.integrable] at h
  exact h

def levyBalance (a : ℝ) (φ ψ : ℝ → ℝ) (y : ℝ) :=
  ψ y * (a*(φ y)^(a-1) - ∫ z in Ioi (0:ℝ), z*(1-exp (-(z*φ y))) ∂nu a)

theorem levy_cancel (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data φ) (ψ : ℝ → ℝ) :
    levyBalance a φ ψ = (fun _ => 0) := by
  funext y
  have hr : (nu a).restrict (Ioi 0) = nu a :=
    Measure.restrict_eq_self_of_ae_mem (Levy.ae_pos a)
  unfold levyBalance
  rw [hr]
  simp_rw [mul_comm _ (φ y)]
  rw [Levy.first ha (hf.nn y),sub_self,mul_zero]

theorem levy_drift_zero (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data φ) (ψ : ℝ → ℝ) (μ : State) :
    transform φ μ * SPDE.eval μ (levyBalance a φ ψ) = 0 := by
  rw [levy_cancel ha hf]
  simp only [SPDE.eval,integral_zero,mul_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.gen_remainder
#print axioms Manuscript.Details.levy_cancel
#print axioms Manuscript.Details.levy_drift_zero

