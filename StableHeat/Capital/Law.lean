import StableHeat.Surge

/-! The law biased by the endpoint difference and its deterministic-time densities. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


def bias (P : Measure Ω) (X Y : Path Ω) (m₀ t : ℝ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (capital X Y t ω/m₀))
abbrev shifted (P : Measure Ω) (X Y : Path Ω) (m₀ : ℝ) := bias P X Y m₀ 1

structure Share {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
    (_H : Twin N μ η X Y u v) (m₀ : ℝ) : Prop where
  positive : 0 < m₀
  init : mass μ - mass η = m₀

omit [IsProbabilityMeasure P] in
lemma Twin.initial_cap (H : Twin N μ η X Y u u') :
    ∀ᵐ ω ∂P, capital X Y 0 ω = mass μ - mass η := by
  filter_upwards [H.high.initial,H.low.initial] with ω hx hy
  rw [capital,hx,hy]

namespace Share
variable (q₀ : Share H m₀)
include q₀

omit [IsProbabilityMeasure P] in
lemma cap0 : ∀ᵐ ω ∂P, capital X Y 0 ω = m₀ :=
  H.initial_cap.mono fun _ hw => hw.trans q₀.init

lemma avg (ht : t ∈ Icc (0:ℝ) 1) : (∫ ω, capital X Y t ω ∂P) = m₀ := by
  simpa only [Measure.restrict_univ,integral_const,probReal_univ,one_smul] using
    (H.cap_set (s := 0) le_rfl ht.1 ht.2 MeasurableSet.univ).trans
      (setIntegral_congr_ae MeasurableSet.univ (q₀.cap0.mono fun _ h _ => h))

omit [IsProbabilityMeasure P] in
lemma density (ht : t ∈ Icc (0:ℝ) 1) : ∀ᵐ ω ∂P, 0 ≤ capital X Y t ω/m₀ :=
  (H.capital_nn ht).mono fun _ h => div_nonneg h q₀.positive.le

lemma probability (ht : t ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (bias P X Y m₀ t) := by
  constructor
  rw [bias,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((H.cap_int ht).div_const _) (q₀.density ht),
    integral_div,q₀.avg ht,div_self q₀.positive.ne',ENNReal.ofReal_one]

lemma prob : IsProbabilityMeasure (shifted P X Y m₀) := q₀.probability ⟨zero_le_one,le_rfl⟩

lemma past (ht : t ∈ Icc (0:ℝ) 1) :
    (shifted P X Y m₀).trim (ℱ.le t) = (bias P X Y m₀ t).trim (ℱ.le t) := by
  refine @Measure.ext _ (ℱ t) _ _ fun E hE => ?_
  rw [trim_measurableSet_eq (ℱ.le _) hE,trim_measurableSet_eq (ℱ.le _) hE,shifted,bias,bias,
    withDensity_apply _ (ℱ.le _ _ hE),withDensity_apply _ (ℱ.le _ _ hE),
    ← ofReal_integral_eq_lintegral_ofReal ((H.cap_int (t := 1) ⟨zero_le_one,le_rfl⟩).div_const _).integrableOn
      (ae_restrict_of_ae (q₀.density ⟨zero_le_one,le_rfl⟩)),
    ← ofReal_integral_eq_lintegral_ofReal ((H.cap_int ht).div_const _).integrableOn
      (ae_restrict_of_ae (q₀.density ht)),integral_div,integral_div,H.cap_set ht.1 ht.2 le_rfl hE]

lemma expect (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U) :
    (∫ ω, U ω ∂shifted P X Y m₀) = (∫ ω, capital X Y t ω * U ω ∂P)/m₀ := by
  rw [integral_trim (ℱ.le _) hm.stronglyMeasurable,q₀.past ht,
    ← integral_trim (ℱ.le _) hm.stronglyMeasurable,bias,
    integral_withDensity_eq_integral_toReal_smul
      (((H.cap_read ht.1).mono (ℱ.le _) le_rfl).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  filter_upwards [q₀.density ht] with ω hw
  rw [smul_eq_mul,ENNReal.toReal_ofReal hw,div_mul_eq_mul_div]

lemma integrate (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U)
    (hi : Integrable (fun ω => capital X Y t ω * U ω) P) :
    Integrable U (shifted P X Y m₀) := by
  apply integrable_of_integrable_trim (ℱ.le t)
  rw [q₀.past ht]
  refine Integrable.trim _ ?_ hm.stronglyMeasurable
  rw [bias,integrable_withDensity_iff
    (((H.cap_read ht.1).mono (ℱ.le _) le_rfl).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hi.div_const m₀).congr ?_
  filter_upwards [q₀.density ht] with ω hw
  rw [ENNReal.toReal_ofReal hw,mul_comm,mul_div_assoc]

end Share
end StableHeat.Growth
