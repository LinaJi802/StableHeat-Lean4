import checks.CompactExpectation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
variable [IsProbabilityMeasure P] {K : Set (Lone T)}

theorem uniform_displacement (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d > 0,
      Budget P (fun w => displacement l (sampleField R μ T d w)) ε := by
  obtain ⟨c,hc,hi⟩ := norm_excess R ha μ hT (show 0 < ε/8 by positivity)
  obtain ⟨K,hk,hp⟩ := uniform_tight R ha μ hT (show 0 < ε/8/c by positivity)
  filter_upwards [compact_uniform hk (half_pos hε)] with l hl d hd
  exact compact_budget (sampleField_meas R μ T d) hk hc hε (hp d hd) (hi d hd) hl

omit [IsProbabilityMeasure P] in
lemma mean_limit (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    Tendsto (fun l => ∫ w, ‖F w - delayed l (F w)‖ ∂P) atTop (𝓝 0) := by
  have he (X : Lone T) (l) : ‖X - delayed l X‖ = displacement l X := by
    rw [displacement,dist_comm,dist_eq_norm]
  simp_rw [he]
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun w => 2 * ‖F w‖)
    (fun l => ((displacement_meas T l).comp hm).aestronglyMeasurable) (hi.const_mul _)
    (fun l => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · exact (Real.norm_of_nonneg (show 0 ≤ displacement l (F w) from dist_nonneg)).trans_le
      (delayed_bound _ _)
  exact tendsto_iff_dist_tendsto_zero.mp (delayed_limit (F w))

variable {D₀ : ℕ → ℝ}

theorem mean_sup_limit (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hd : ∀ i, 0 < D₀ i) :
    Tendsto (fun l => ⨆ i, ∫ w, ‖sampleField R μ T (D₀ i) w -
      delayed l (sampleField R μ T (D₀ i) w)‖ ∂P) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_displacement R ha μ hT (half_pos hε)] with l hl
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg
    (Real.iSup_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)))]
  refine lt_of_le_of_lt (ciSup_le fun i => ?_) (half_lt_self hε)
  have he (X : Lone T) : ‖X - delayed l X‖ = displacement l X := by
    rw [displacement,dist_comm,dist_eq_norm]
  simp_rw [he]
  exact (hl _ (hd i)).le

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.uniform_displacement
#print axioms Manuscript.Mesh.mean_limit
#print axioms Manuscript.Mesh.mean_sup_limit

