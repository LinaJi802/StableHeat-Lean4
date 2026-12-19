import checks.LocalACBound
import checks.ShiftedBall

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

theorem sample_bound (p : graph) (t : ℝ) : sample p t ^ 2 ≤ 5 * ‖p‖ ^ 2 := by
  let r := sample p
  let d := speed p
  let k (x : ℝ) := d x*r x + r x*d x
  have hr := sample_square p
  have hd := sample_energy p
  have hi := hr.add hd
  have hm : MemLp r 2 volume := (Lp.memLp _).ae_eq (sample_ae p)
  have hn : MemLp d 2 volume := (gauge_domain (form_domain p)).deriv
  have hk : Integrable k := (hn.integrable_mul hm).add (hm.integrable_mul hn)
  have ha : LocalAC (fun x => r x ^ 2) := by
    simp_rw [sq]
    exact fun R hR => (sample_ac p R hR).mul (sample_ac p R hR)
  have hb : ∀ᵐ x, HasDerivAt (fun t => r t ^ 2) (k x) x := by
    simp_rw [sq]
    filter_upwards [sample_deriv p] with x hx
    exact hx.mul hx
  refine (ac_uniform ha hr.int hb hk t).trans ((integral_mono hk.norm hi.int ?_).trans
    (hi.le.trans (by linarith)))
  intro x
  change ‖d x*r x+r x*d x‖ ≤ r x ^ 2 + d x ^ 2
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [sq_nonneg (d x+r x)]
  linarith only [sq_nonneg (d x-r x)]

def evaluation (t : ℝ) : graph →L[ℝ] ℝ :=
  (traceAt t).mkContinuous 3 (fun p => by
    change ‖sample p t‖ ≤ 3 * ‖p‖
    rw [Real.norm_eq_abs]
    nlinarith [sample_bound p t,sq_abs (sample p t),norm_nonneg p])

theorem pointwise_limit {z : ℕ → graph} (hz : WeakLimit z p) (t : ℝ) :
    Tendsto (fun n => sample (z n) t) atTop (𝓝 (sample p t)) :=
  hz (evaluation t)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.sample_bound
#print axioms Manuscript.Sobolev.evaluation
#print axioms Manuscript.Sobolev.pointwise_limit

