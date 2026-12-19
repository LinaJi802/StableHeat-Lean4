import checks.WindowVariance

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a L h b : ℝ}

/-- Lines 1009–1018. The four intermediate expressions include the
exact multiplier √(4πhW), the heat convolution, and the variance ratio. -/
theorem window_transport (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hb : 0 < b) (hle : b ≤ h^γ a) (hL : 0 ≤ L) (hLb : L*b ≤ 1/2) (x z : ℝ) :
    let W := logWidth a h b
    let t := waitTime h W
    let H := t+h
    let v := variance h W
    let Z := diff a h L b x
    let A := heatCap a * h^(-p a)
    let B := A * √(4*π*h*W)
    Z t z ≤ Heat.P (t-h) (Z h) z ∧
    Heat.P (t-h) (Z h) z ≤ B * Heat.P (t-h) (heatTest (2*h*W) x) z ∧
    B * Heat.P (t-h) (heatTest (2*h*W) x) z = B * K v (z-x) ∧
    B * K v (z-x) = A * (2*h*W/v)^(1/2:ℝ) * exp (-((z-x)^2)/(2*v)) ∧
    A * (2*h*W/v)^(1/2:ℝ) * exp (-((z-x)^2)/(2*v)) ≤
      wideConst a * W^p a * H^(-p a) * exp (-(2*(z-x)^2)/(5*H)) := by
  intro W t H v Z A B
  have hW : 1 ≤ W := width_ge hb hle
  have hw := zero_lt_one.trans_le hW
  have hg := heatCap_pos ha
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hu : 0 < 2*h*W := by positivity
  obtain ⟨ht,hH,hH',hv,hv'⟩ := interval_geometry hh hW
  have hd := heatTest_data hh x
  have hf := hd.scale hL
  have hk := hd.scale (inv_pos.mpr hb).le
  have ho (w) := mul_le_mul_of_nonneg_right (coeff_le hb hLb) (hd.nn w)
  refine ⟨delta_restart ha hf hk ho hh ht z,?_,congrArg (B * ·)
    (P_K (sub_nonneg.mpr ht) hu z x),?_,?_⟩
  · have hi (w) : Z h w ≤ B*heatTest (2*h*W) x w := by
      unfold B
      rw [← variance_sqrt hh hw]
      exact widened ha hf hk hh hb hle x (fun _ => rfl) w
    rw [← P_scale]
    exact P_mono ((hk.sol ha h).toBB.sub (hf.sol ha h).toBB)
      ((heatTest_data hu x).scale hB.le).toBB hi (t-h) z
  · unfold B
    rw [mul_assoc A,gaussian_identity hh hw,← mul_assoc A]
  · rw [mul_assoc A]
    exact (mul_le_mul_of_nonneg_left (envelope_two_fifths hh hw hH hv hv' (z-x))
      hA.le).trans (mul_le_mul_of_nonneg_right
        (window_power ha hh hw hH hH') (exp_pos _).le)

theorem window_initial (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hb : 0 < b) (hle : b ≤ h^γ a) (hL : 0 ≤ L) (hLb : L*b ≤ 1/2) (x z : ℝ) :
    let W := logWidth a h b
    let t := waitTime h W
    let H := t+h
    diff a h L b x t z ≤ wideConst a * W^p a * H^(-p a) * exp (-((z-x)^2)/((5/2)*H)) := by
  intro W t H
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := window_transport ha hh hb hle hL hLb x z
  rw [show -((z-x)^2)/((5/2)*H) = -(2*(z-x)^2)/(5*H) by field_simp]
  exact h₁.trans (h₂.trans (h₃.le.trans (h₄.le.trans h₅)))

end Details

end Manuscript

#print axioms Manuscript.Details.window_transport
#print axioms Manuscript.Details.window_initial

