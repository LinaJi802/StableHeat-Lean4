import checks.CostAtEvent

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
local notation "Z" => Quadratic.secondLog N X Y u u' h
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

open Quadratic

variable (q : Share H z)
    (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hb : exp 1 < b) (hW : WeightBounds a δ ρ σ)
include q hd hy hm hw hs hz ht hδ hb hW


theorem retention_by_density (hcut : 0 < M) (hh : h ≤ log b/b) :
    bracketMean H₁ Y₂ (ell h) L₂ ≤ bracketMean H₁ E₃ (ell h) L₂ + tails a M C₃ b ∧
    bracketMean H₁ E₃ (ell h) L₂ ≤ 1 ∧
    costConstant a * costScale a δ b * bracketMean H₁ E₃ (ell h) L₂ ≤ 20 := by
  have hI := verified_tilt q hd hy hm hw hz hs
  have hM := verified_drift q hd hy hm hw hz hs ht
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₁ := path_costs q hd hy hm hw hs hz ht hI hM hδ.1 hb hW hcut
  obtain ⟨hS,hk⟩ := slices_from_stopping (M := M) q hd hy hm hw hs hz ht hδ hb
  have hl : 0 < ell h := by linarith [hw.lower]
  obtain ⟨h₂,h₃⟩ := retained_by_slices hl (period_pos hδ.1 (log_gt_one hb).le).le
    (large_b hb) hS (h₁.mono fun _ h => h.1) hk
  refine ⟨h₂,h₃,retention_ceiling hl hk ?_⟩
  filter_upwards [joint_paths q hd hy hm hw hz hs ht,
    under_second_law q hd hy hm hw hs hz ht hδ] with w hpaths hR
  have hp := hpaths.1
  exact kept_charge (Q := Q₂) (period_pos hδ.1 (log_gt_one hb).le).le
    (large_b hb) hw.alpha hp.budget
    (hp.live.price_by_density hw hs ⟨q.positive,hz⟩ ht hp.path hδ.1 hb hh hR)

theorem both_window_bounds (hcut : 0 < M) (hh : h ≤ log b/b)
    (hc : Envelope a ε)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂Q₀) ≤ L) :
    meanFloor a ρ b L₂ σ M (ell h) (stopError a ε D R L h)
      (averageConstant a R D d c B C K) ≤ bracketMean H₁ E₃ (ell h) L₂ + tails a M C₃ b ∧
    costConstant a * costScale a δ b * bracketMean H₁ E₃ (ell h) L₂ ≤ 20 := by
  have hI := verified_tilt q hd hy hm hw hz hs
  have hM := verified_drift q hd hy hm hw hz hs ht
  have hP := ProductInput.of_centered q hd hy hm hw hs hz ht hI hδ hb hW
    (verified_reward (M := M) q hd hy hm hw hz hs ht hδ hb hW rfl)
  have hp := finite_by_stopping q hd hy hm hw hs hz ht hI hM hδ.1 hb hW hcut hc hl hP
  obtain ⟨hu,_,he⟩ := retention_by_density q hd hy hm hw hs hz ht hδ hb hW hcut hh
  exact ⟨hp.trans hu,he⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.retention_by_density
#print axioms StableHeat.Growth.Sampling.both_window_bounds

