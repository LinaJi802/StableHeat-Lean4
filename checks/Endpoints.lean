import checks.Variation
import StableHeat.Gap

/-! The second estimate of (3.9) and (3.10) with the precise weight and
Gaussian L² norm from the manuscript. The local lower bound holds for
any fixed finite radius, and the majorant is valid on the entire line. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

open SPDE

def wz (a ε : ℝ) (g : ℝ → ℝ) (t z : ℝ) :=
  t^p a * exp (z^2/2) * pulse a ε * B a (pulse a ε) g t (√t*z)

def wScaled (a ε : ℝ) (g : ℝ → ℝ) (t z : ℝ) :=
  (t/ε)^ρ a (Lambda a) * wz a ε g t z

lemma wScaled_eq (he : 0 < ε) (ht : 0 < t) (g z) :
    wScaled a ε g t z =
      exp (z^2/2) * (ε^(-Lambda a) * B a (pulse a ε) g t (√t*z) / amp (Lambda a) t) := by
  have hv : (t/ε)^ρ a (Lambda a) * t^p a * pulse a ε =
      ε^(-Lambda a) / amp (Lambda a) t := by
    rw [div_rpow ht.le he.le,← pulse_eq a he,amp,rpow_neg ht.le,div_inv_eq_mul,
      show t^(Lambda a+1/2) = t^ρ a (Lambda a) * t^p a by
        rw [← rpow_add ht]; congr 1; unfold ρ; ring]
    have := rpow_pos_of_pos he (ρ a (Lambda a))
    field_simp
  unfold wScaled wz
  linear_combination exp (z^2/2) * B a (pulse a ε) g t (√t*z) * hv

lemma envelope_id (z : ℝ) : exp (z^2/6) = Form.Z * Gap.envelope z := by
  have := Form.Z_pos
  rw [Gap.envelope,Gap.renorm,wide,bell,amp,K]
  simp only [one_rpow,sqrt_one,one_mul,div_one,mul_one]
  rw [← div_div,← mul_div_assoc,mul_div_cancel₀ _ this.ne',← exp_sub]
  congr 1
  ring

lemma B_flow_limit (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hg : Data g) (t x) :
    Tendsto (fun n => flow a ε (mesh n) g t x) atTop
      (𝓝 (ε^(-Lambda a) * B a (pulse a ε) g t x)) := by
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos a he).le,hg⟩
  exact (H.diff_mesh t x).const_mul _

namespace Model
variable (M : Model a)

lemma w_upper (he : ε ∈ Ioc (0:ℝ) 1) (ht : ε ≤ t) (hg : Data g) (z) :
    |wScaled a ε g t z| ≤ M.edge * exp (z^2/6) := by
  have hp := he.1.trans_le ht
  let x := √t*z
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos a he.1).le,hg⟩
  have hh := le_of_tendsto (B_flow_limit M.ha he.1 hg t x)
    ((eventually_hit M.ha he).mono fun _ h => M.wide_upper h hg ht x)
  have ha := amp_pos (Lambda a) hp
  have hn := (H.B_bounds hp x).1
  rw [wScaled_eq he.1 hp,abs_of_nonneg (mul_nonneg (exp_pos _).le
    (div_nonneg (mul_nonneg (rpow_nonneg he.1.le _) hn) ha.le))]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh ha.le) (exp_pos _).le).trans
  rw [wide,bell,show x/√t = z by exact mul_div_cancel_left₀ _ (sqrt_pos_of_pos hp).ne',
    show M.edge * (amp (Lambda a) t * exp (-(1/3)*z^2)) / amp (Lambda a) t =
      M.edge * exp (-(1/3)*z^2) by field_simp,
    mul_left_comm,← exp_add]
  exact le_of_eq (by ring_nf)

include M in
theorem endpoints (R : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ ε, ∀ z, |z| ≤ R →
      wScaled a ε zero t z ∈ Icc c C := by
  obtain ⟨c,hc,h⟩ := M.lower R
  refine ⟨c,hc,M.edge * exp (R^2/6),mul_pos M.edge_pos (exp_pos _),?_⟩
  intro ε he t ht z hz
  have hp := he.1.trans_le ht
  have hu := ge_of_tendsto (B_flow_limit M.ha he.1 data_zero t (√t*z))
    ((eventually_hit M.ha he).mono fun _ H => h H ht _
      (by rw [mul_div_cancel_left₀ _ (sqrt_pos_of_pos hp).ne']; exact hz))
  refine ⟨?_,(le_abs_self _).trans ((M.w_upper he ht data_zero z).trans ?_)⟩
  · rw [wScaled_eq he.1 hp]
    exact ((le_div_iff₀ (amp_pos _ hp)).mpr hu).trans (le_mul_of_one_le_left
      (hc.le.trans ((le_div_iff₀ (amp_pos _ hp)).mpr hu)) (one_le_exp_iff.mpr (by positivity)))
  · apply mul_le_mul_of_nonneg_left _ M.edge_pos.le
    rw [exp_le_exp]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hz.trans (le_abs_self _))) (by norm_num)

include M in
theorem gaussian_norm :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ ε, ∀ g, Data g →
      ∃ hm : MemLp (wScaled a ε g t) 2 Form.m, ‖hm.toLp _‖ ≤ C := by
  let D := fun z => (M.edge * Form.Z) * Gap.envelope z
  have hi : MemLp D 2 Form.m := Gap.envelope_mem.const_mul _
  refine ⟨1 + ‖hi.toLp _‖,by positivity,?_⟩
  intro ε he t ht g hg
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos a he.1).le,hg⟩
  have hb (z) : ‖wScaled a ε g t z‖ ≤ D z := by
    rw [Real.norm_eq_abs]
    exact (M.w_upper he ht hg z).trans_eq (by rw [envelope_id,← mul_assoc])
  have hf : Measurable (wScaled a ε g t) := by
    have hm := slice H.B_meas t
    unfold wScaled wz
    fun_prop
  have hm := hi.mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hm,le_trans ?_ (le_add_of_nonneg_left zero_le_one)⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm.coeFn_toLp,hi.coeFn_toLp] with z h₁ h₂
  rw [h₁,h₂,Real.norm_eq_abs (D z)]
  exact (hb z).trans (le_abs_self _)

end Model

#print axioms StableHeat.Mix.Model.endpoints
#print axioms StableHeat.Mix.Model.gaussian_norm

end StableHeat.Mix
