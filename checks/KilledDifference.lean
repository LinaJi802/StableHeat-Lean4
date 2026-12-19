import checks.LinearAtCenter
import checks.WindowIndicator
import checks.ReflectedTest

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Smoothing
variable {a L b h s t x : ℝ} {f g : ℝ → ℝ}

lemma classical_delta (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) :
    Pointwise (delta a f g) (deltaSource a f g) := by
  simpa only [div_one,delta,deltaSource] using!
    ((absorption hg ha).2.divide_sub (absorption hf ha).2 1)

theorem delta_derivative (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hle : ∀ z, f z ≤ g z) (hL : 0 ≤ L) (hh : 0 < h)
    (hi : ∀ z, L*heatTest h x z ≤ f z) (ht : 0 < t) (z : ℝ) :
    let Z := delta a f g
    deriv (fun r => Z r z) t ≤ 1/2*deriv (deriv (Z t)) z -
      a*pointV a L (t+h) (z-x)^(a-1)*Z t z := by
  dsimp only
  rw [((classical_delta ha hf hg).dt t ht z).deriv,sub_eq_add_neg]
  exact add_le_add le_rfl (delta_killing ha hf hg hle hL hh hi ht z)

theorem quotient_derivative (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    {ε : ℝ} (he : 0 < ε) (hL : 0 ≤ L) (hh : 0 < h) (hi : ∀ z, L*heatTest h x z ≤ f z)
    (ht : 0 < t) (z : ℝ) :
    let Z := quotient a ε f g
    deriv (fun r => Z r z) t ≤ 1/2*deriv (deriv (Z t)) z -
      a*pointV a L (t+h) (x-z)^(a-1)*Z t z := by
  have hd := delta_killing ha hf (show Data (perturbed f g ε) from hf.add (hg.scale he.le))
    (perturbed_order hg he f) hL hh hi ht z
  have hy : pointV a L (t+h) (x-z) = pointV a L (t+h) (z-x) := by
    rw [← neg_sub z x,Statement.pointV_even ha hL (add_pos ht hh)]
  dsimp only
  rw [((quotient_classical ha hf hg he).1.dt t ht z).deriv,hy,sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  simpa only [deltaSource,reaction,delta,Linear.kill,quotient,quotientSource,
    neg_sub_neg,neg_sub,neg_div,mul_div_assoc] using! div_le_div_of_nonneg_right hd he.le

def diff (a h L b x : ℝ) := delta a (fun w => L*heatTest h x w)
  (fun w => b⁻¹*heatTest h x w)

/-- Lines 988–992. Time zero is allowed for the two pointwise bounds. -/
theorem diff_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hh : 0 < h)
    (hL : 0 ≤ L) (hle : L*b ≤ 1/2) (x : ℝ) :
    let Z := diff a h L b x
    (∀ t ≥ 0, ∀ z, 0 ≤ Z t z ∧ Z t z ≤ b⁻¹*K (t+h) (z-x)) ∧
    (∀ t > 0, ∀ z, deriv (fun r => Z r z) t ≤ 1/2*deriv (deriv (Z t)) z -
      a*pointV a L (t+h) (z-x)^(a-1)*Z t z) := by
  have hd := heatTest_data hh x
  have hf := hd.scale hL
  have hg := hd.scale (inv_pos.mpr hb).le
  have ho (w) := mul_le_mul_of_nonneg_right (coeff_le hb hle) (hd.nn w)
  refine ⟨fun t ht z => ⟨delta_nn ha hf hg ho t z,?_⟩,
    fun _ ht z => delta_derivative ha hf hg ho hL hh (fun _ => le_rfl) ht z⟩
  exact (sub_le_self _ ((hf.sol ha t).nn z)).trans
    ((hg.le ha t z).trans_eq (heatTest_prop (inv_pos.mpr hb).le hh ht z x))

end Details

end Manuscript

#print axioms Manuscript.Details.classical_delta
#print axioms Manuscript.Details.delta_derivative
#print axioms Manuscript.Details.quotient_derivative
#print axioms Manuscript.Details.diff_bounds

