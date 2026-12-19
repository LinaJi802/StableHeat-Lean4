import checks.RadialCost
import checks.SpectralInterface

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid
variable {τ C : ℝ}

lemma start_nn (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hT : 0 < T) (x μ) :
    0 ≤ rayStart E T x μ :=
  mixed_nn (ray_data ha E x hT).2 _ _

lemma first_self (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (hT : 0 < T) (x μ) :
    firstValue E μ μ T x = rayStart E T x μ :=
  Real.sqrt_mul_self (start_nn ha E hT x μ)

lemma first_bound (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (hC : ∀ z, |G E z| ≤ C) (hT : 0 < T) (x : ℝ) (μ : State) :
    firstValue E μ μ T x ≤ C * T^(-Lambda a - 1/2) * mass μ := by
  have hh := ray_data ha E x hT
  rw [first_self ha E hT,rayStart,mixed]
  refine (mul_le_of_le_one_left (eval_nn _ hh.2.nn)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ hh.1.nn)))).trans ?_
  refine (le_abs_self _).trans (bound_eval μ ?_)
  intro y
  rw [rayW,sub_zero,Geometric.kernel,Geometric.shape,abs_mul,
    abs_of_pos (rpow_pos_of_pos hT _),neg_add,← sub_eq_add_neg,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (rpow_nonneg hT.le _)

lemma start_meas {S : Type*} [MeasurableSpace S] {R X : S → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (μ : State)
    (hR : Measurable R) (hX : Measurable X) :
    Measurable (fun z => rayStart E (R z) (X z) μ) := by
  have hv := mkernel (spectral_by_energy.1 a ha).smooth.continuous.measurable (p a)
    (hR.sub (measurable_const (a := 0))) hX
  have hw := mkernel (G_cont E).measurable (Lambda a + 1/2)
    (hR.sub (measurable_const (a := 0))) hX
  exact (hv.stronglyMeasurable.integral_prod_right' (ν := (μ : Measure ℝ))).measurable.neg.exp.mul
    (hw.stronglyMeasurable.integral_prod_right' (ν := (μ : Measure ℝ))).measurable

lemma first_meas (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (μ η : State) :
    Measurable (Function.uncurry (firstValue E μ η)) :=
  ((start_meas ha E μ measurable_fst measurable_snd).mul
    (start_meas ha E η measurable_fst measurable_snd)).sqrt

theorem ray_chain (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    ∃ C > 0, ∀ T > 0, ∀ x : ℝ,
      (1/2:ℝ≥0∞) * (∫⁻ w, ∫⁻ s in Ioc 0 T, radialCost E u v x s (T-s) w ∂volume ∂P) ≤
        ENNReal.ofReal (firstValue E μ μ T x) ∧
      firstValue E μ μ T x ≤ C * T^(-Lambda a-1/2) * mass μ := by
  obtain ⟨C,hC,h⟩ := G_bound E
  exact ⟨C,hC,fun _ hT x => ⟨first_inequality hx hy ha E x hT,first_bound ha E h hT x μ⟩⟩

end Details

end Manuscript

#print axioms Manuscript.Details.start_nn
#print axioms Manuscript.Details.first_self
#print axioms Manuscript.Details.first_bound
#print axioms Manuscript.Details.first_meas
#print axioms Manuscript.Details.ray_chain
