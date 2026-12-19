import checks.WeightEventInequality

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma rare_cost (hs : 0 < z) (hx : MemLp X 2 P) (hv : (∫ w, X w ^ 2 ∂P) ≤ z^2)
    (hb : P.real B ≤ 1/4096) : (∫ w in B, |X w| ∂P) ≤ z/64 := by
  have h (w : Ω) : 128*z*|X w| ≤ X w^2 + (64*z)^2 := by
    nlinarith only [sq_nonneg (|X w| - 64*z),sq_abs (X w)]
  have h' := integral_mono (μ := P.restrict B)
    ((hx.integrable (by norm_num)).abs.integrableOn.const_mul (128*z))
    (hx.integrable_sq.integrableOn.add (integrable_const ((64*z)^2))) h
  simp only [Pi.add_apply] at h'
  rw [integral_const_mul,integral_add hx.integrable_sq.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at h'
  have hl : (∫ w in B, X w^2 ∂P) ≤ z^2 :=
    (setIntegral_le_integral hx.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hv
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h',hl,mul_le_mul_of_nonneg_right hb (sq_nonneg (64*z))]

omit [IsProbabilityMeasure P] in
lemma abs_lp (hx : MemLp X 2 P) : MemLp (fun w => |X w|) 2 P := by
  simpa only [Real.norm_eq_abs] using hx.norm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.rare_cost
#print axioms Manuscript.Mesh.abs_lp

