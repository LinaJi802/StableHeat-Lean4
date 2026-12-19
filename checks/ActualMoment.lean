import checks.RetentionCeiling

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Joint versions and the finite-window first moment under the
actual stopped measure H. -/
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
local notation "P₃" => piSpeed X Y u u' a h C
local notation "C₃" => K + ratioConstant a
local notation "E₃" => Windows.kept Q₂ a b L₂ M
local notation "A₃" => Windows.charged Q₂ a b L₂ M

omit [IsProbabilityMeasure P] in
theorem event_meas (H : Twin N μ η X Y u u') (hw : Wide a h)
    (hd : 0 ≤ d) (hc : 0 ≤ C) (hδ : 0 < δ) (hb : exp 1 < b)
    (ht : AEMeasurable T₁ H₁)
    (hs : ∀ᵐ w ∂H₁, w.1 ∈ Laplace.rect ∧ T₁ w ≤ spanTime h w.1.1) :
    AEMeasurable (Function.uncurry A₃) ((H₁).prod V₂) ∧
    AEMeasurable (Function.uncurry E₃) ((H₁).prod V₂) := by
  obtain ⟨Q',hq,he⟩ := observed_versions H hw hd hc hδ ht b
  have hl : 0 ≤ ell h := by linarith [hw.lower]
  have hL := (period_pos hδ (log_gt_one hb).le).le
  constructor
  · refine (hq.charged_meas a b L₂ M).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and hs),
      Measure.quasiMeasurePreserving_snd.ae (days_in (ell h) L₂)] with q hv hu
    exact ((hv.1 hv.2.1).accounts hl hL (hw.span hv.2.1.1).1 hu a b M).1
  refine (hq.kept_meas a b L₂ M).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and hs),
    Measure.quasiMeasurePreserving_snd.ae (days_in (ell h) L₂)] with q hv hu
  exact ((hv.1 hv.2.1).accounts hl hL (hw.span hv.2.1.1).1 hu a b M).2

theorem actual_moment (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b)
    (hN : MomentInput H₁ Q₂ P₃ (ell h) C₃ L₂ M) :
    bracketMean H₁ A₃ (ell h) L₂ ≤ exp (M+C₃*price a b) := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have hi := (event_meas (M := M) H hw ht.guard.le ht.spatial.positive.le
    hδ hb hM.time (h₀.mono fun _ h => h.1)).1
  refine (charged_mean (by linarith only [hw.lower]) (period_pos hδ (log_gt_one hb).le).le
    (ht.logCost H.ha).le (large_b hb) ?_ hN hi).2
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  filter_upwards [hu.ae_le (live_ae q (tiny_le hz) hy hm hw),hu.ae_le hI.regular,h₀]
    with w hl he hp
  have hh := hl.good hw hs ⟨q.positive,hz⟩ he
  exact ⟨⟨hh.horizon.1,hp.2.2.2⟩,hl.slows hw hs ⟨q.positive,hz⟩ ht hh⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.event_meas
#print axioms StableHeat.Growth.Sampling.actual_moment

