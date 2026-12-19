import checks.DirectAtomData

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a s y b τ : ℝ} {μ : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}

/-- Lines 804–808, with a real parameter tending to infinity. -/
theorem atom_limit (h : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) :
    Tendsto (fun L : ℝ => ∫ ω, exp (-(L*u s ω y)) ∂P) atTop
      (𝓝 (P.real {ω | u s ω y = 0})) ∧
    P.real {ω | u s ω y = 0} = transform (infiniteTest a s y) μ := by
  suffices ht : Tendsto (fun L : ℝ => ∫ ω, exp (-(L*u s ω y)) ∂P) atTop
      (𝓝 (P.real {ω | u s ω y = 0})) by
    refine ⟨ht,tendsto_nhds_unique ht ?_⟩
    apply (laplace_tends ha hd.1 y μ).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact (h.point_laplace ha hd hL).symm
  let A := {ω | u s ω y = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun (h.predictable.sample _ _) measurable_const
  rw [← integral_indicator_one hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) (ae_of_all _ fun ω => ?_)
  · filter_upwards [eventually_ge_atTop 0] with L hL
    exact (density_exp_int h hL s y).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with L hL
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hL (h.nonneg _ _ _))
  · rcases (h.nonneg s ω y).eq_or_lt with hz | hp
    · simp [A,← hz]
    · rw [indicator_of_notMem (show ω ∉ A from hp.ne')]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hp))

lemma laplace_above_zero {L : ℝ} (h : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) (hL : 0 ≤ L) :
    (∫ ω in {ω | 0 < u s ω y}, exp (-(L*u s ω y)) ∂P) =
      transform (diracTest a L s y) μ - transform (infiniteTest a s y) μ := by
  let A := {ω | u s ω y = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun (h.predictable.sample _ _) measurable_const
  have e : {ω | 0 < u s ω y} = Aᶜ := by
    ext ω
    exact (h.nonneg s ω y).lt_iff_ne.trans (ne_comm)
  rw [e,setIntegral_compl hm (density_exp_int h hL s y),h.point_laplace ha hd hL,
    ← (atom_limit h ha hd).2]
  congr 1
  refine Eq.trans (setIntegral_congr_fun hm (g := fun _ => 1) ?_) ?_
  · intro ω hω
    simp [show u s ω y = 0 from hω]
  · simp [A]

end Details

end Manuscript

#print axioms Manuscript.Details.atom_limit
#print axioms Manuscript.Details.laplace_above_zero

