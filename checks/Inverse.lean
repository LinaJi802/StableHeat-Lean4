import checks.Transport

/-! Deterministic-time change of law. Extinction under the original law
is allowed. For the cutoff pair, the exponentially decaying initial
mass gives the reciprocal martingale without an extinction term. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE
open scoped ENNReal NNReal
variable {a d s t : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {A : Set Ω}
variable {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}
variable [IsProbabilityMeasure Q]

def lives (D : ℝ → Ω → ℝ) (t : ℝ) := {w | 0 < D t w}

namespace Backed
variable (W : Backed P ℱ Q D m₀)
include W

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma lives_read (ht : t ∈ Icc (0:ℝ) 1) : MeasurableSet[ℱ t] (lives D t) :=
  measurableSet_lt measurable_const (W.read _ ht)

omit [IsProbabilityMeasure P] in
lemma lives_earlier (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∀ᵐ w ∂P, 0 < D t w → 0 < D s w := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  have hm := (W.lives_read hs').compl
  have he : Q (lives D s)ᶜ = 0 := ae_iff.mp (W.positive hs')
  have hz : (∫ w in (lives D s)ᶜ, D t w ∂P) = 0 := by
    have h := W.event t ht' _ (ℱ.mono hst _ hm)
    rw [measureReal_def,he,ENNReal.toReal_zero] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right W.pos.ne'
  have hi := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (W.nn _ ht'))
    (W.int _ ht').integrableOn).mp hz
  filter_upwards [(ae_restrict_iff' (ℱ.le _ _ hm)).mp hi] with w hw
  intro hp
  exact of_not_not fun h => hp.ne' (hw h)

omit [IsProbabilityMeasure P] in
lemma divide_int (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U) (hi : Integrable U P) :
    Integrable (fun w => U w / D t w) Q := by
  apply integrable_of_integrable_trim (ℱ.le t)
  rw [W.past_measure ht]
  refine Integrable.trim _ ?_ (hm.div (W.read _ ht)).stronglyMeasurable
  rw [integrable_withDensity_iff
    (((W.read _ ht).mono (ℱ.le _) le_rfl).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((hi.indicator (ℱ.le _ _ (W.lives_read ht))).div_const m₀).congr ?_
  filter_upwards [W.nn _ ht] with w hw
  rw [ENNReal.toReal_ofReal (div_nonneg hw W.pos.le)]
  rcases hw.eq_or_lt with h|h
  · rw [indicator_of_notMem (show w ∉ lives D t from h.not_lt),← h]
    simp
  rw [indicator_of_mem (show w ∈ lives D t from h)]
  change 0 < D t w at h
  have := W.pos
  field_simp

omit [IsProbabilityMeasure P] in
lemma divide_event (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U)
    (hA : MeasurableSet[ℱ t] A) :
    (∫ w in A, U w / D t w ∂Q) = (∫ w in A ∩ lives D t, U w ∂P)/m₀ := by
  rw [W.transfer (U := fun w => U w / D t w) ht (hm.div (W.read _ ht)) hA,
    ← setIntegral_indicator (ℱ.le _ _ (W.lives_read ht))]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [W.nn _ ht] with w hw
  rcases hw.eq_or_lt with h|h
  · rw [indicator_of_notMem (show w ∉ lives D t from h.not_lt),← h,Pi.zero_apply,zero_mul]
  rw [indicator_of_mem (show w ∈ lives D t from h),mul_div_cancel₀ _ h.ne']

lemma inverse_int (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => (D t w)⁻¹) Q := by
  simpa only [one_div] using W.divide_int ht measurable_const (integrable_const (1:ℝ))

/-- The numerator is the conditional survival probability under P. -/
theorem reciprocal (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Q[(fun w => (D t w)⁻¹) | ℱ s] =ᵐ[Q]
      fun w => P[(lives D t).indicator (fun _ => (1:ℝ)) | ℱ s] w / D s w := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  have ht₀ := ℱ.le _ _ (W.lives_read ht')
  let U := P[(lives D t).indicator (fun _ => (1:ℝ)) | ℱ s]
  have hm : Measurable[ℱ s] U := stronglyMeasurable_condExp.measurable
  have hi := W.divide_int hs' hm integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _) (W.inverse_int ht')
    (fun _ _ _ => hi.integrableOn) ?_ (hm.div (W.read _ hs')).aestronglyMeasurable).symm
  intro A hA _
  rw [W.divide_event hs' hm hA,
    setIntegral_condExp (ℱ.le _) ((integrable_const _).indicator ht₀)
      (hA.inter (W.lives_read hs')),
    setIntegral_indicator ht₀]
  simp_rw [← one_div]
  rw [W.divide_event ht' measurable_const (ℱ.mono hst _ hA)]
  have h : A ∩ lives D s ∩ lives D t =ᵐ[P] A ∩ lives D t := by
    filter_upwards [W.lives_earlier hs hst ht] with w hw
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hw h.2⟩,h.2⟩⟩
  rw [Measure.restrict_congr_set h]

/-- A nonnegative supermartingale at deterministic times. -/
theorem reciprocal_le (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Q[(fun w => (D t w)⁻¹) | ℱ s] ≤ᵐ[Q] fun w => (D s w)⁻¹ := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  refine past_le stronglyMeasurable_condExp.measurable (W.read _ hs').inv
    integrable_condExp (W.inverse_int hs') ?_
  intro A hA
  rw [setIntegral_condExp (ℱ.le _) (W.inverse_int ht') hA]
  simp_rw [← one_div]
  rw [W.divide_event ht' measurable_const (ℱ.mono hst _ hA),W.divide_event hs' measurable_const hA,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) W.pos.le
  filter_upwards [W.lives_earlier hs hst ht] with w hw
  exact fun h => ⟨h.1,hw h.2⟩

theorem reciprocal_eq (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hp : ∀ᵐ w ∂P, 0 < D t w) :
    Q[(fun w => (D t w)⁻¹) | ℱ s] =ᵐ[Q] fun w => (D s w)⁻¹ := by
  have hm : MeasurableSet[ℱ s] {w | P[(lives D t).indicator (fun _ => (1:ℝ)) | ℱ s] w ≠ 1} :=
    (measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const).compl
  have hv : (lives D t).indicator (fun _ => (1:ℝ)) =ᵐ[P] fun _ => 1 :=
    hp.mono fun w hw => indicator_of_mem (show w ∈ lives D t from hw) _
  have he := condExp_congr_ae (m := ℱ s) hv
  rw [condExp_const (ℱ.le s)] at he
  have hz := W.event _ ⟨hs,hst.trans ht⟩ _ hm
  rw [Measure.restrict_eq_zero.mpr (ae_iff.mp he),integral_zero_measure,zero_div] at hz
  have hh := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  have hi : P[(lives D t).indicator (fun _ => (1:ℝ)) | ℱ s] =ᵐ[Q] fun _ => 1 := ae_iff.mpr hh
  filter_upwards [W.reciprocal hs hst ht,hi] with w hw hh'
  rw [hw,hh',one_div]

end Backed
end StableHeat.Growth

namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d s t m₀ : ℝ} {μ η : State} {w : World}

def delivered (a d : ℝ) (μ : State) (t : ℝ) (w : World) :=
  ∫⁻ p, response a d μ t w p univ ∂N w

lemma mass_split (ha : 0 < a) (hd : 0 ≤ d) (h : Good a d μ w) (t) :
    delivered a d μ t w ≠ ∞ ∧ mass (state a d μ t w) =
      fade a d t * mass μ + (delivered a d μ t w).toReal := by
  have hi := measure_ne_top (state a d μ t w : Measure ℝ) univ
  rw [h.raw ha hd,rawState_apply _ _ _ _ _ MeasurableSet.univ,ENNReal.add_ne_top] at hi
  have he : mass (state a d μ t w) = ((state a d μ t w : Measure ℝ) univ).toReal := by
    rw [← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,mass]
  refine ⟨hi.2,?_⟩
  rw [he,h.raw ha hd,rawState_apply _ _ _ _ _ MeasurableSet.univ,
    ENNReal.toReal_add hi.1 hi.2,first,smul_apply,smul_eq_mul,diffuse_total,
    survival,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (mass_nn _)]
  rfl

/-- In the cutoff system, the original law already gives simultaneous
strict positivity, even in between jumps. -/
theorem Couple.excess_floor (G : Couple a d μ η m₀) :
    ∀ᵐ w ∂base a, ∀ t : ℝ, exp (-kill a d*t)*m₀ ≤ excess a d μ η t w := by
  have ha := zero_lt_one.trans G.ha.1
  filter_upwards [good G.ha G.hd μ,good G.ha G.hd η] with w hμ hη
  intro t
  have hi := mass_split ha G.hd.le hμ t
  have hj := mass_split ha G.hd.le hη t
  have hh : delivered a d η t w ≤ delivered a d μ t w :=
    lintegral_mono fun p => response_mono ha (comparison ha d G.order w) t p univ
  change fade a d t*m₀ ≤ mass (state a d μ t w) - mass (state a d η t w)
  rw [hi.2,hj.2,← G.init]
  linarith only [ENNReal.toReal_mono hi.1 hh]

theorem Couple.equivalence (G : Couple a d μ η m₀) :
    biased a d μ η m₀ ≪ base a ∧ base a ≪ biased a d μ η m₀ := by
  refine ⟨withDensity_absolutelyContinuous _ _,?_⟩
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact ((mexcess a d μ η 1).div_const m₀).ennreal_ofReal.aemeasurable
  filter_upwards [G.excess_floor] with w hw
  exact (ENNReal.ofReal_pos.mpr (div_pos ((mul_pos (exp_pos _) G.pos).trans_le (hw 1)) G.pos)).ne'

theorem Couple.inverse_mass (G : Couple a d μ η m₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    let Q₀ := biased a d μ η m₀
    Q₀[(fun w => (excess a d μ η t w)⁻¹) | flow a s] =ᵐ[Q₀]
      fun w => (excess a d μ η s w)⁻¹ := by
  let _ := G.prob
  exact G.backed.reciprocal_eq hs hst ht
    (G.excess_floor.mono fun _ h => (mul_pos (exp_pos _) G.pos).trans_le (h t))

end StableHeat.Cut
#print axioms StableHeat.Growth.Backed.reciprocal
#print axioms StableHeat.Growth.Backed.reciprocal_le
#print axioms StableHeat.Growth.Backed.reciprocal_eq

#print axioms StableHeat.Cut.Couple.excess_floor
#print axioms StableHeat.Cut.Couple.equivalence
#print axioms StableHeat.Cut.Couple.inverse_mass

