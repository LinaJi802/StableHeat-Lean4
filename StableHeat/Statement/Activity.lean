import StableHeat.Statement.Cutoff
import StableHeat.Statement.Atoms

/-! Effective points of the truncated noise on a bounded time interval. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem cutoff_activity (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    ∀ᵐ w ∂P, ∀ T : ℝ, {p : Mark | N.N w {p} ≠ 0 ∧ p.1 ∈ Ioc 0 T ∧
      d < cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2}.Finite := by
  filter_upwards [N.extend.reads,N.extend.config_law.quasiMeasurePreserving.ae (Cut.good ha hd μ)]
    with w hw hh T
  change Cloud.N (N.extend.config w) = N.N w at hw
  apply (hh.active_finite T).subset
  rintro p ⟨hp,ht,hd'⟩
  rw [← hw] at hp
  refine ⟨⟨ht,?_⟩,(hh.atPoint hp).2.1.1⟩
  rw [hh.bill_eq (zero_lt_one.trans ha.1) hd.le hp,ENNReal.ofReal_pos,Cut.J_pos]
  unfold cutoffDensity Counting.buildDensity at hd'
  rw [Real.coe_toNNReal _ ht.1.le] at hd'
  exact hd'

end StableHeat.Statement

