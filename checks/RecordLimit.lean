import checks.RecordPayment

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {F G : Poisson.Field Record} {U : Poisson.Field Ω} {g : Mark → ℝ}
  {D : ℕ → Poisson.Field Record} {C : Record → ℝ} {W : Ω → ℝ}

/-- A single deterministic sequence of raw schedules witnesses the stochastic
integral on the record space. Both limiting assertions are almost sure. -/
structure RecordLimit (a s t : ℝ) (Q : Measure Record)
    (F : Poisson.Field Record) (C : Record → ℝ) : Prop where
  finite : FiniteAction Q a F
  approx : ∃ D : ℕ → Poisson.Field Record, (∀ n, Plan a history.rightCont t s (D n)) ∧
    (∀ᵐ R ∂Q, Tendsto (fun n => charge a (D n) F R) atTop (𝓝 0)) ∧
    ∀ᵐ R ∂Q, Tendsto (fun n => pay a (D n) R) atTop (𝓝 (C R))

theorem RecordLimit.lift [IsProbabilityMeasure Q] (hr : RecordLimit a s t Q F C)
    (hl : Law a Q) : LocalIntegral hl.noise s t (F ∘ forget Q) (C ∘ forget Q) := by
  obtain ⟨D,hD,he,hc⟩ := hr.approx
  have hd (n) : Plan a (stage Q) t s (D n ∘ forget Q) :=
    (hD n).pull (augment_adapted Q history.rightCont)
  choose Y V hy using fun n => (hd n).realize hl.noise
  refine ⟨⟨hr.finite.meas.comp (((mforget Q).comp measurable_fst).prodMk measurable_snd),
    hr.finite.finite⟩,_,Y,V,hy,he,?_⟩
  have hp : ∀ᵐ R ∂Q.completion, Tendsto
      (fun n => pay a (D n) (forget Q R)) atTop (𝓝 (C (forget Q R))) := hc
  filter_upwards [hp,ae_all_iff.mpr fun n => (hy n).payment_eq] with R h h'
  exact h.congr' (Eventually.of_forall fun n => (h' n).symm)

variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

theorem RecordLimit.condition (hr : RecordLimit a s t (P.map Z) F C)
    (hz : Measurable Z) (hb : Measurable B) :
    ∀ᵐ i ∂P.map B, RecordLimit a s t (condDistrib Z B P i) F C := by
  obtain ⟨D,hD,he,hc⟩ := hr.approx
  filter_upwards [transfer_ae hz hb hr.finite.finite,transfer_ae hz hb he,
    transfer_ae hz hb hc] with i hi hu hv
  exact ⟨⟨hr.finite.meas,hi⟩,D,hD,hu,hv⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.RecordLimit.lift
#print axioms StableHeat.Restart.RecordLimit.condition

