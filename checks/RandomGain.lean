import checks.BranchGain

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Side Growth
variable {A : Set Ω} {b d' L R K : ℝ}

lemma RandomTwin.weighted_eq (H : RandomTwin N X Y u v) (b) :
    result b ∘ encode N X Y =ᵐ[P] weighted X Y b 0 1 := by
  filter_upwards [matches_encode Side.high N X Y H.high.cadlag,
    matches_encode Side.low N X Y H.low.cadlag] with w hx hy
  simp only [comp_apply,result,weighted,gainStep,capital,hx.2,hy.2,Side.pick,
    max_eq_left zero_le_one,max_self]

variable [IsProbabilityMeasure P]

/-- Testing against one arbitrary event known initially suffices, even if
the original filtration is not countably generated. -/
theorem RandomTwin.lower (H : RandomTwin N X Y u v) (G : IntervalRule a R L b d)
    (hA : MeasurableSet[ℱ 0] A) (hg : ∀ w ∈ A, Admissible d R (X 0 w) (Y 0 w))
    (hi : Integrable (capital X Y 0) P) (hj : Integrable (weighted X Y b 0 1) P) :
    L * (∫ w in A, capital X Y 0 w ∂P) ≤ ∫ w in A, weighted X Y b 0 1 w ∂P := by
  have hz := mencode N H.high.observed H.low.observed
  have hb := mkey H.high.observed H.low.observed hA
  have he := H.weighted_eq b
  rw [←integral_const_mul]
  refine le_trans ?_ (integral_congr_ae (ae_restrict_of_ae he)).le
  refine conditional_lower (hb.mono (ℱ.le _) le_rfl) (key_read X Y A) hz
    (mresult b) (hj.congr he.symm) (hi.const_mul L) ?_
  filter_upwards [H.on_key hA] with w hw hw'
  exact G.gain hw (hg w hw')

universe u₀

/-- Uniform conditional version of the single-interval estimate.
The constants work on arbitrary original probability spaces. -/
theorem conditional_gain (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (R L : ℝ) :
    ∃ b > 0, ∃ d > 0,
    ∀ {Ω : Type u₀} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω},
      RandomTwin N X Y u v → MeasurableSet[ℱ 0] A →
      (∀ w ∈ A, Admissible d R (X 0 w) (Y 0 w)) →
      Integrable (capital X Y 0) P → Integrable (weighted X Y b 0 1) P →
      L * (∫ w in A, capital X Y 0 w ∂P) ≤ ∫ w in A, weighted X Y b 0 1 w ∂P := by
  obtain ⟨b,d,hg⟩ := interval_rule ha hp R L
  exact ⟨b,hg.bound,d,hg.small,fun H => H.lower hg⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.RandomTwin.weighted_eq
#print axioms StableHeat.Restart.RandomTwin.lower
#print axioms StableHeat.Restart.conditional_gain

