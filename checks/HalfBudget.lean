import checks.HalfLaw

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! First moment of Π at τ₀. At each observation point integrate under P,
using E[M_s] = z. This step does not estimate a ratio by replacing the
random denominator with its mean. -/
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
local notation "W₀" => halfWeight X Y μ η a z h

def firstLimit (a C h : ℝ) := firstCap a C * exp (p a*(ell h/2))

lemma firstLimit_pos (hc : 0 < C) (a h) : 0 < firstLimit a C h := by
  unfold firstLimit firstCap; positivity

lemma half_site (q : Share H z) (hw : Wide a h) (hc : 0 < normGap μ η a z h)
    (hC : 0 < C) (b : ℝ × ℝ) (hb : b ∈ rect) :
    (∫⁻ w, W₀ (b,w) * ENNReal.ofReal (startPi X Y a h C (b,w)) ∂P) ≤
      ENNReal.ofReal (firstLimit a C h / normGap μ η a z h) := by
  have hs := hw.half_in b hb
  have hs' := Icc_subset_Icc_right hb.1.2 hs
  have hz := q.positive
  have ht : 1/2 ≤ b.1+h := by linarith [hb.1.1,hw.step.1]
  let B := firstLimit a C h / normGap μ η a z h
  have hB : 0 < B := div_pos (firstLimit_pos hC _ _) hc
  have hfin : Budget P (fun w => B*(Mₜ (halfTime h b) w / z)) B := by
    refine ⟨?_,((H.cap_int hs').div_const z).const_mul _,?_⟩
    · filter_upwards [H.order] with w hw'
      exact mul_nonneg hB.le (div_nonneg (sub_nonneg.mpr (mass_le (hw' _ hs'))) hz.le)
    rw [integral_const_mul,integral_div,q.avg hs',div_self hz.ne',mul_one]
  refine le_trans (lintegral_mono_ae ?_) hfin.cap
  filter_upwards [H.order,bounds q hb.1.2 hw.step.1 b.2] with w ho hg
  have hn := div_nonneg (hg _ hs).1 hc.le
  have ht' := start_cost H.ha hC.le hz ht (ho _ hs') (t := ell h/2) (x := b.2)
    (d := G X Y a z h b.1 b.2 (halfTime h b) w) (hg _ hs).2
  dsimp only [halfWeight,observedGap]
  rw [← ENNReal.ofReal_mul hn]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold B
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ht' hc.le

theorem TiltInput.start_cap (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z)
    (q : Share H z) (hw : Wide a h) (hc : 0 < normGap μ η a z h) (hC : 0 < C) :
    (∫⁻ b, ENNReal.ofReal (startPi X Y a h C b) ∂H₁) ≤
      ENNReal.ofReal (firstLimit a C h / normGap μ η a z h) := by
  have hm := start_meas H hw hC.le
  rw [J₁.half_integral q hw hc hm (start_past H hw hC.le),
    lintegral_prod (fun b => W₀ b * ENNReal.ofReal (startPi X Y a h C b)) ((half_meas H hw z).mul hm.ennreal_ofReal)]
  refine (lintegral_mono_ae (rectangle.mono fun b hb => half_site q hw hc hC b hb)).trans ?_
  rw [lintegral_const,(ENNReal.toReal_eq_one_iff _).mp sample_size,mul_one]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.half_site
#print axioms StableHeat.Growth.Sampling.TiltInput.start_cap

