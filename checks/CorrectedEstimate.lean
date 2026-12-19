import checks.CorrectedUpper

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}
variable [IsProbabilityMeasure P]

theorem corrected : CorrectedEstimate.{u} := by
  intro a ha
  refine ⟨build a,?_⟩
  intro Ω m P hP 𝓕 N hn μ
  let R := bundle hn
  constructor
  · intro d hd
    exact ⟨(cutoff_iff R).mpr (Statement.cutoff_equation R ha hd μ),
      upper R ha hd μ,strict R ha hd⟩
  intro T hT φ hs hk I J hi
  have he : Tendsto (fun d => 4 * printed a d T μ φ) (𝓝[>] 0) (𝓝 0) := by
    have hp := sub_pos.mpr ha.2
    have hc : Continuous (fun d => 4 * printed a d T μ φ) := by
      unfold printed
      exact continuous_const.mul (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le))
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [printed,zero_rpow hp.ne',mul_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact .of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ((upper R ha hd μ T hT φ hs hk).2 _ _ (hi d hd)).2

theorem counterexample : Counterexample := by
  unfold Counterexample
  intro a d μ
  let R := HalfLine.down (Counting.toRain (Cloud.noise a))
  have ha : a ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num [a]
  have hd : 0 < d := by norm_num [d]
  have hm : μ ≠ 0 := by
    have hh : (μ : Measure ℝ) univ = 1 := by
      change Measure.dirac (0:ℝ) univ = 1
      simp
    intro h
    rw [h] at hh
    exact zero_ne_one hh
  obtain ⟨X,hX⟩ := corrected.{0} a ha
  have h := (hX (noise R) μ).1 d hd
  exact ⟨_,_,_,(inferInstance : IsProbabilityMeasure (Cloud.base a).completion),
    _,R.N,X.process R.N μ d,X.field R.N μ d,noise R,h.1,h.2.1,h.2.2 hm⟩

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.corrected
#print axioms Manuscript.Replacement.counterexample

