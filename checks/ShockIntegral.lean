import checks.RatesProcess

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {μ : State} {φ m : ℝ → ℝ}
lemma shock_integral (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data φ) (hm : Represents μ m) :
    Integrable (fun q : ℝ × ℝ => κ ((bg a φ m q.1)*q.2)) (marks a) ∧
    (∫ q, κ ((bg a φ m q.1)*q.2) ∂marks a) =
      SPDE.eval μ (Growth.source a φ) := by
  have ha' := zero_lt_one.trans ha.1
  have hn y : 0 ≤ bg a φ m y := mul_nonneg (hf.nn y) (root_nonneg _ (hm.nn y))
  have hb : Measurable (bg a φ m) := hf.meas.mul (hm.meas.pow_const (1/a))
  have hme : Measurable (fun q : ℝ × ℝ => κ ((bg a φ m q.1)*q.2)) :=
    (show Measurable κ by unfold κ; fun_prop).comp ((hb.comp measurable_fst).mul measurable_snd)
  have he y : (∫ z, κ ((bg a φ m y)*z) ∂nu a) =
      (m y * Growth.source a φ y) := by
    simp only [κ,Levy.laplace ha (hn y),base_power ha' hf hm.slice]
  have hi : Integrable (fun q : ℝ × ℝ => κ ((bg a φ m q.1)*q.2)) (marks a) := by
    rw [marks,integrable_prod_iff hme.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (show Integrable (fun z => κ (bg a φ m y*z)) (nu a) from Ito.κ_int (x := bg a φ m y) ha (hn y)),?_⟩
    have hp y z : 0 ≤ κ ((bg a φ m y)*z) := κ_nn _
    simp only [Real.norm_of_nonneg (hp _ _),he]
    exact hm.slice.integral (power_data hf ha'.le).toBB
  refine ⟨hi,?_⟩
  rw [marks,integral_prod _ hi,hm.eval,pair]
  simp only [he]


end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.shock_integral

