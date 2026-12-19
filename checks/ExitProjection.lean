import checks.EventProjection

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma exit_iff {M : ℝ → ℝ} :
    firstMass t c M < r ↔ ∃ s < r, s ∈ exitSet t c M := by
  constructor
  · intro h
    obtain ⟨s,hs,h'⟩ := exists_lt_of_csInf_lt (show (exitSet t c M).Nonempty from
      ⟨t,Or.inl rfl⟩) h
    exact ⟨s,h',hs⟩
  rintro ⟨s,hs,h⟩
  have h₁ : BddBelow (exitSet t c M) := by
    refine ⟨min t 0,?_⟩
    rintro x (rfl|hx)
    · exact min_le_left _ _
    exact (min_le_right _ _).trans hx.1
  exact lt_of_le_of_lt (csInf_le h₁ h) hs

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z


omit [IsProbabilityMeasure P] in
theorem exit_time (H : Twin N μ η X Y u u') [SFinite P] (h c : ℝ) :
    AEMeasurable (fun w : (ℝ × ℝ) × Ω =>
      massClock h w.1.1 c (fun t => capital X Y t w.2)) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  let e : ((ℝ × ℝ) × Ω) → ℝ := fun w => firstMass w.1.1 c (fun t => capital X Y t w.2)
  let A := {q : ((ℝ × ℝ) × Ω) × ℝ | q.2 = q.1.1.1 ∨ 0 ≤ q.2 ∧ c < capital X' Y' q.2 q.1.2}
  have hm : Measurable (fun q : ((ℝ × ℝ) × Ω) × ℝ => (q.1.2,q.2)) := by fun_prop
  have hM : Measurable (fun q : ((ℝ × ℝ) × Ω) × ℝ => capital X' Y' q.2 q.1.2) :=
    ((Twin.mass_meas.comp hx).sub (Twin.mass_meas.comp hy)).comp hm
  have ha : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd (by fun_prop)).union
      ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_const hM))
  have he : AEMeasurable e (sample.prod P) := by
    refine debut ha ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with w hw
    intro r
    unfold e
    rw [exit_iff]
    refine exists_congr fun s => and_congr_right fun _ => or_congr Iff.rfl ?_
    refine and_congr_right fun hs => ?_
    simp only [capital,hw.1 s hs,hw.2 s hs]
  have ht : AEMeasurable (fun w : ((ℝ × ℝ) × Ω) => w.1.1+h) (sample.prod P) :=
    (show Measurable (fun w : ((ℝ × ℝ) × Ω) => w.1.1+h) by fun_prop).aemeasurable
  exact (ht.div (ht.sub he)).log

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.exit_iff
#print axioms StableHeat.Growth.Sampling.exit_time

