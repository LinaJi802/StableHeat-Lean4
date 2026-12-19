import StableHeat.Statement.Reflection
import StableHeat.Statement.TransformLimit

/-! Formula (u:laplace) and the mass at zero, for any representative
of the point-source solution and any profile satisfying the defining limit. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem profile_limit {f : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hf : IsProfile a f)
    (V : ℝ → ℝ → ℝ → ℝ) (hv : ∀ L > 0, PointSource a L (V L))
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun L => V L s x) atTop (𝓝 (s^(-p a)*f (x/√s))) := by
  rw [(isProfile_iff ha).mp hf]
  have ht := ((spectral.1 a ha).from_dirac (x/√s)).comp
    (tendsto_id.atTop_mul_const (rpow_pos_of_pos hs (γ a)))
  apply (ht.const_mul (s^(-p a))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simp only [comp_apply,id_eq,Heat.measureV_point a
    (mul_nonneg hL.le (rpow_nonneg hs.le (γ a)))]
  rw [← Heat.point_scaling ha hL.le hs]
  exact congrFun ((pointSource_iff.mpr (Heat.point_mild ha hL.le)).unique
    (hv L hL) ha hL.le hs) x

theorem point_laplace (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ z ∂spacetime, ∀ L ≥ 0, ∀ V, PointSource a L V →
    (∫ w, exp (-(L*densityOn u w z)) ∂P) =
      exp (-(∫ x, V z.1 (z.2-x) ∂(μ : Measure ℝ))) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  filter_upwards [hu.density_point] with z hd L hL V hv
  have he : V z.1 = Heat.pointV a L z.1 :=
    hv.unique (pointSource_iff.mpr (Heat.point_mild ha hL)) ha hL hd.1
  have h (x : ℝ) : V z.1 (z.2-x) = diracTest a L z.1 z.2 x := by
    rw [he,← neg_sub x z.2,pointV_even ha hL hd.1 (x-z.2)]
    rfl
  simp only [h]
  exact hu.point_laplace ha hd hL

theorem density_atom (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {f : ℝ → ℝ} (hf : IsProfile a f) :
    ∀ᵐ z ∂spacetime, P.real {w | densityOn u w z = 0} =
      exp (-(∫ x, z.1^(-p a)*f ((z.2-x)/√z.1) ∂(μ : Measure ℝ))) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  filter_upwards [hu.density_point] with z hd
  have h (x : ℝ) : f ((z.2-x)/√z.1) = F a ((x-z.2)/√z.1) := by
    rw [(isProfile_iff ha).mp hf,← neg_sub x z.2,neg_div,(spectral.1 a ha).even]
  simp only [h]
  exact hu.density_atom ha hd

theorem heat_laplace (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (y) (hL : 0 ≤ L) :
    (∫ w, exp (-(L*average X s h y w)) ∂P) =
      exp (-(∫ x, Heat.functionV a (fun v => L*kernel h (y-v)) s x ∂(μ : Measure ℝ))) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  have h₁ := hu.laplace ha ((heatTest_data hh y).scale hL) hs
  simp only [transform,eval_scale] at h₁
  simp only [average_eq,kernel_sub]
  exact h₁

end StableHeat.Statement
