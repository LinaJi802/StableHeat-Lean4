import checks.ObservedWeight

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

/-- B records the past through s and V the evolution up to t. Both
observations can take arbitrary values in their indicated spaces. -/
theorem conditional_capital [StandardBorelSpace Z] [Nonempty Z]
    (q : Share H m₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hb : Measurable[ℱ s] B) (hv : Measurable[ℱ t] V)
    (hf : Measurable f) (hg : Measurable g)
    (he : capital X Y s =ᵐ[P] f ∘ B) (hu : capital X Y t =ᵐ[P] g ∘ V) :
    letI := q.prob
    ∀ᵐ i ∂(Q₀).map B, 0 < f i ∧ condDistrib V B Q₀ i =
      (condDistrib V B P i).withDensity (fun z => ENNReal.ofReal (g z / f i)) := by
  have := q.prob
  have hi := observation_law q ⟨hs,hst.trans ht⟩ hb hf he
  have hj := observation_law q ⟨hs.trans hst,ht⟩
    ((hb.mono (ℱ.mono hst) le_rfl).prodMk hv) (hg.comp measurable_snd) hu
  have h0 := q.positive
  have hp : ∀ᵐ i ∂(Q₀).map B, 0 < f i := by
    rw [hi,ae_withDensity_iff (hf.div_const m₀).ennreal_ofReal]
    refine .of_forall fun i h => ?_
    by_contra! h'
    exact h (ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg h' h0.le))
  filter_upwards [hp,conditional_ratio (hb.mono (ℱ.le _) le_rfl)
    (hv.mono (ℱ.le _) le_rfl) (hf.div_const m₀).ennreal_ofReal
    (hg.div_const m₀).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
    (fun _ => ENNReal.ofReal_ne_top) hi hj] with i hi' hw
  refine ⟨hi',hw.trans ?_⟩
  congr 1
  funext z
  rw [← ENNReal.ofReal_div_of_pos (div_pos hi' h0)]
  congr 1
  field_simp

end StableHeat.Restart

#print axioms StableHeat.Restart.conditional_capital

