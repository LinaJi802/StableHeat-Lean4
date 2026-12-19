import checks.ActualMoment

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Simultaneous finite-scale estimates for Bᵤ on an ordered pair. -/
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

theorem actual_retention (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M)
    (hN : MomentInput H₁ Q₂ P₃ (ell h) C₃ L₂ M) (hh : h ≤ log b/b) :
    bracketMean H₁ Y₂ (ell h) L₂ ≤ bracketMean H₁ E₃ (ell h) L₂ + tails a M C₃ b ∧
    bracketMean H₁ E₃ (ell h) L₂ ≤ 1 ∧
    costConstant a * costScale a δ b * bracketMean H₁ E₃ (ell h) L₂ ≤ 20 := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have h₁ := path_costs q hd hy hm hw hs hz ht hI hM hδ hb hr hcut
  obtain ⟨hi,hk⟩ := event_meas (M := M) H hw ht.guard.le ht.spatial.positive.le
    hδ hb hM.time (h₀.mono fun _ h => h.1)
  have hl : 0 < ell h := by linarith [hw.lower]
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  have he := hu.ae_le ((live_ae q (tiny_le hz) hy hm hw).and hI.regular)
  have hs' : ∀ᵐ w ∂H₁, (Q₂).exhausts w ∧ (Q₂).slows P₃ (ell h) C₃ w := by
    filter_upwards [he,h₀] with w hw' hp
    have hg := hw'.1.good hw hs ⟨q.positive,hz⟩ hw'.2
    exact ⟨⟨hg.horizon.1,hp.2.2.2⟩,hw'.1.slows hw hs ⟨q.positive,hz⟩ ht hg⟩
  obtain ⟨h₂,h₃⟩ := retained_mean hl (period_pos hδ (log_gt_one hb).le).le
    (ht.logCost H.ha).le (large_b hb) hs' hN hi (h₁.mono fun _ h => h.1) hk
  refine ⟨h₂,h₃,retention_ceiling hl hk ?_⟩
  filter_upwards [he,h₀] with w hw' hp
  have hg := hw'.1.good hw hs ⟨q.positive,hz⟩ hw'.2
  exact hw'.1.charged_path hw hs ⟨q.positive,hz⟩ ht hg hδ hb hh hp.2.2.1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.actual_retention

