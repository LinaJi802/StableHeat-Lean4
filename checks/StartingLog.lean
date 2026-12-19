import checks.LogBudget

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two initial estimates in the paragraph before (4.13) for the
law of the ordered solutions and the actual sample of (4.5). -/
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


open Laplace
variable {K : ℝ}

def initialRatio (a R D C : ℝ) := firstCap a C / floorGap a R D

lemma initialRatio_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D) (hc : 0 < C) (R) :
    0 < initialRatio a R D C :=
  div_pos (by unfold firstCap; positivity) (Laplace.floor_pos ha hd _)

lemma Wide.half_span (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1) :
    ell h / 2 ∈ Icc (0:ℝ) (spanTime h t) :=
  ⟨by linarith [hw.lower],by linarith [hw.lower,(hw.span ht).1]⟩

theorem TiltInput.starting (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z)
    (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hC : Confining a C K) :
    let B := initialRatio a R D C
    let I := startPi X Y a h C
    Budget H₁ I (B * exp (p a * (ell h/2))) ∧
      Budget H₁ (fun b => log (I b)) (B + p a * (ell h/2)) := by
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  have h₁ : ∀ᵐ b ∂H₁, Live X Y u u' a z h b := hu.ae_le (live_ae q hz hy hm hw)
  let _ := Laplace.probability q hd hz hy hm hw.step
  let _ := J₁.probability
  have hp := Laplace.floor_pos H.ha hd R
  have hn := (normalize q hd hz hy hm hw.step).2.1
  have hc := hp.trans_le hn
  have hs : ∀ᵐ b ∂H₁, 1 ≤ startPi X Y a h C b :=
    h₁.mono fun b hb => hb.pi_one hw q.positive hC (hw.half_span hb.inRect.1)
  have he := (start_meas H hw hC.positive.le).mono_ac (changed_ac P X Y u u' μ η a z h Z)
  suffices hi : Budget H₁ (startPi X Y a h C)
      (initialRatio a R D C * exp (p a * (ell h/2))) from ⟨hi,log_budget hs hi⟩
  apply budget_cap he (hs.mono fun _ h => zero_le_one.trans h)
    (mul_nonneg (initialRatio_pos H.ha hd hC.positive R).le (exp_pos _).le)
  refine (J₁.start_cap q hw hc hC.positive).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [initialRatio,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (firstLimit_pos hC.positive _ _).le hp hn

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.initialRatio_pos
#print axioms StableHeat.Growth.Sampling.Wide.half_span
#print axioms StableHeat.Growth.Sampling.TiltInput.starting

