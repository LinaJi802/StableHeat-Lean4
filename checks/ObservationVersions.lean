import checks.WindowAgreement

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A measurable representative for the entire window, with no
identification required at times beyond the original observation. -/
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

variable {B K : ℝ}
local notation "T₁" => finish X Y u u' a z h Z
local notation "Y₀" => yValue Y a h d
local notation "L₀" => lValue X Y a h C
local notation "J₀" => jValue X Y u u' a h
local notation "Y₁" => ySpeed X Y u u' a h d
local notation "L₁" => lSpeed X Y u u' a h C
local notation "W₁" => workRate X Y u u' a h d C
local notation "V₁" => costTime X Y u u' a z h d C Z
local notation "B₁" => cutHeight X Y a h
variable {ρ σ M : ℝ}
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "V₂" => days (ell h) L₂
local notation "Y₂" => Windows.paid Q₂ a b L₂ M
local notation "W₂" => Windows.spent Q₂ a ρ b (ell h) L₂ σ M

omit [IsProbabilityMeasure P] in
theorem observed_versions (H : Twin N μ η X Y u u') (hw : Wide a h)
    (hd : 0 ≤ d) (hc : 0 ≤ C) (hδ : 0 < δ)
    (ht : AEMeasurable T₁ H₁) (b : ℝ) :
    ∃ Q' : Windows ((ℝ × ℝ) × Ω), Q'.Borel ∧
      ∀ᵐ w ∂H₁, w.1 ∈ Laplace.rect →
        Windows.Same (observed X Y u u' a z h d C b δ Z) Q' w (spanTime h w.1.1) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  let Q' := { observed X' Y' u u' a z h d C b δ Z with T := ht.mk T₁ }
  have hr := read_window H.ha hd hc hx hy H.high.predictable H.low.predictable h
  have hu : ∀ᵐ w ∂H₁, agrees X Y X' Y' w.2 :=
    (changed_ac _ _ _ _ _ _ _ _ _ _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
      (hx'.and hy'))
  have hv : Measurable (Function.uncurry (terminalValue Y' a b δ h)) :=
    (measurable_const.mul (zoom_read hy (broad_data hδ).meas a h)).neg.exp
  refine ⟨Q',⟨ht.measurable_mk,hr.old,hr.log,hr.cost,hv⟩,?_⟩
  filter_upwards [hu,ht.ae_eq_mk] with w he hh hb
  refine ⟨hh.symm,fun _ h => (he.at_time hw hb h d C u u').1,
    fun _ h => (he.at_time hw hb h d C u u').2.1,
    fun _ h => (he.at_time hw hb h d C u u').2.2,?_⟩
  intro t ht'
  change terminalValue Y' a b δ h w t = terminalValue Y a b δ h w t
  simp only [terminalValue,amount,zoomRead,oldTime,he.2 _ (hw.actual hb.1 ht').1.1]

omit [IsProbabilityMeasure P] in
theorem window_meas (H : Twin N μ η X Y u u') (hw : Wide a h)
    (hd : 0 ≤ d) (hc : 0 ≤ C) (hδ : 0 < δ) (hb : exp 1 < b)
    (ht : AEMeasurable T₁ H₁)
    (hs : ∀ᵐ w ∂H₁, w.1 ∈ Laplace.rect ∧ T₁ w ≤ spanTime h w.1.1) :
    AEMeasurable (Function.uncurry Y₂) ((H₁).prod V₂) ∧
    AEMeasurable (Function.uncurry W₂) ((H₁).prod V₂) := by
  obtain ⟨Q',hq,he⟩ := observed_versions H hw hd hc hδ ht b
  have hl : 0 ≤ ell h := by linarith [hw.lower]
  have hL := (period_pos hδ (log_gt_one hb).le).le
  constructor
  · refine (hq.paid_meas a b L₂ M).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and hs),
      Measure.quasiMeasurePreserving_snd.ae (days_in (ell h) L₂)] with q hv hu
    exact (hv.1 hv.2.1).paid hl hL (hw.span hv.2.1.1).1 hu a b M
  refine (hq.spent_meas a ρ b (ell h) L₂ σ M).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and hs),
    Measure.quasiMeasurePreserving_snd.ae (days_in (ell h) L₂)] with q hv hu
  exact (hv.1 hv.2.1).spent hl hL (hw.span hv.2.1.1).1 hv.2.2 hu a ρ b σ M

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.observed_versions
#print axioms StableHeat.Growth.Sampling.window_meas

