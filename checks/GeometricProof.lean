import checks.GroundRepresentative
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

variable {a s τ T h x y L K δ : ℝ} {μ : State} {f g φ : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω}

def extendD {Ω : Type*} (u₀ : Density Ω) : SPDE.Density Ω := fun t => u₀ t.toNNReal

lemma discrepancy_eq (E : Geometric.Ground a) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    discrepancy a (F a) (weightedGround E.unit) f g = Geometric.H E f g := by
  have h₁ : 0 ≤ SPDE.pair f (Geometric.G E) :=
    integral_nonneg fun x => mul_nonneg (hf x) (Geometric.G_pos E x).le
  have h₂ : 0 ≤ SPDE.pair g (Geometric.G E) :=
    integral_nonneg fun x => mul_nonneg (hg x) (Geometric.G_pos E x).le
  unfold discrepancy
  split_ifs with hp
  · have hh : 0 < SPDE.pair f (Geometric.G E) * SPDE.pair g (Geometric.G E) := hp
    exact (Geometric.H_formula E (pos_of_mul_pos_left hh h₂)
      (pos_of_mul_pos_right hh h₁)).symm
  exact (Geometric.H_zero E (le_antisymm (le_of_not_gt hp) (mul_nonneg h₁ h₂))).symm

omit m in
lemma zoom_nn (hu : ∀ t w y, 0 ≤ u₀ t w y) (hh : 0 < h) (a) (w : Site Ω) (z) :
    0 ≤ zoom a h u₀ w z := mul_nonneg (rpow_nonneg hh.le _) (hu _ _ _)

omit [IsProbabilityMeasure P] in
lemma geometric_eq (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (hu : ∀ t w y, 0 ≤ u₀ t w y) (hv : ∀ t w y, 0 ≤ v t w y) (hh : 0 < h) :
    geometric P τ T a (F a) E.unit u₀ v h =
      Geometric.I SPDE.spatialWeight P τ T E (extendD u₀) (extendD v) h := by
  rw [geometric,Projection.raw_rho ha,Geometric.I]
  refine congrArg (_ * ·) (lintegral_congr fun w => ?_)
  exact discrepancy_eq E (zoom_nn hu hh a w) (zoom_nn hv hh a w)

theorem lemma28 : Lemma28.{u} := by
  intro a ha f hf
  rw [(Projection.profile_def ha).mp hf]
  refine ⟨normalized_unique ha,?_⟩
  intro φ hφ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  obtain ⟨E⟩ := ground ha
  rw [(normalized_iff ha E).mp hφ]
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  apply lt_of_eq_of_lt _ (hu.geometric hv ha E hτ T)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  exact congrArg (_ * ·) (geometric_eq ha E hx.2.2.1 hy.2.2.1 hh.1)

end Manuscript

#print axioms Manuscript.discrepancy_eq
#print axioms Manuscript.geometric_eq
#print axioms Manuscript.lemma28

