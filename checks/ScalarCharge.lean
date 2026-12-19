import checks.CostDilation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma zero_scalar (b D ι l : ℝ) : scalarRemainder b D ι (0*l) = 0 := by
  simp [scalarRemainder]

theorem scalar_charge (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hι : |ι| = 1)
    (D : ℝ) (hx : 0 ≤ x) :
    let k := rayK b D ι
    Budget (nu a) (fun l => scalarRemainder b D ι (x*l))
      (4*cAlpha a*x^a*(b/k)^2*splitPower a k) ∧
    4*cAlpha a*x^a*(b/k)^2*splitPower a k =
      4*costConstant a*x^a*(b^2/k^(1+a)) := by
  let k := rayK b D ι
  have hk : 0 < k := rayK_pos hb D ι
  have hh := cost_budget ha hk hx
  have he : Budget (nu a) (fun l => cost k (x*l)) (x^a*(cAlpha a*splitPower a k)) :=
    ⟨hh.nn,hh.int,(scale_cost ha hk hx).le⟩
  constructor
  · refine ((he.scale (by positivity : 0 ≤ 4*(b/k)^2)).bigger
      (show _ ≤ 4*cAlpha a*x^a*(b/k)^2*splitPower a k from le_of_eq (by ring))).mono
        (by unfold scalarRemainder smoothAbs N; fun_prop) ?_ ?_
    · filter_upwards [Levy.ae_pos a] with l hl
      exact (one_sided_integrated hb hι D (mul_nonneg hx hl.le)).1
    filter_upwards [Levy.ae_pos a] with l hl
    exact (one_sided_integrated hb hι D (mul_nonneg hx hl.le)).2
  · change 4*cAlpha a*x^a*(b/k)^2*splitPower a k = 4*costConstant a*x^a*factor a b k
    rw [split_powers ha hk,costConstant,factor_eq _ _ hk]
    ring

theorem scalar_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hι : |ι| = 1)
    (D : ℝ) (hx : 0 ≤ x) :
    Budget (nu a) (fun l => scalarRemainder b D ι (x*l))
      (4*costConstant a*x^a*(b^2/(rayK b D ι)^(1+a))) :=
  (scalar_charge ha hb hι D hx).1.bigger (scalar_charge ha hb hι D hx).2.le

end Details

end Manuscript

#print axioms Manuscript.Details.zero_scalar
#print axioms Manuscript.Details.scalar_charge
#print axioms Manuscript.Details.scalar_estimate

