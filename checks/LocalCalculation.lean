import checks.MarkByCalculus
import StableHeat.Jump.Compensator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE Bands
variable (q : Tune) {a h x : ℝ} {f g : ℝ → ℝ}

/-- Integrate first in the mark at each spatial position. -/
lemma charge_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget (Geometric.spatial a) (q.charge a h x f g)
      (128*q.S a h x f g + 256*q.error a (A h x f g)*(Both.cap a*heatPow a h*A h x f g)) := by
  have hu := A_nn hh hf.nn hg.nn x
  have hn := q.charge_nn a hh hf hg x
  rcases hu.eq_or_lt with h₀|hu
  · have hz := q.charge_zero ha.1 hh hf hg h₀.symm
    refine ⟨hn,(integrable_zero _ _ _).congr hz.symm,?_⟩
    rw [integral_congr_ae hz,q.S_zero ha.1 hh hf hg h₀.symm,← h₀]
    simp
  have hi := q.scalar_bound ha.1 hh hf hg x
  have hs : Budget volume (q.scalar a h x f g) (q.S a h x f g) := ⟨hi.nn,hi.int,le_rfl⟩
  have hw := weight_budget ha.1 hh hf hg x
  have he := q.error_nn a hu.le
  have hk := (hs.scale (by norm_num : (0:ℝ) ≤ 128)).add
    (hw.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) he))
  refine Budget.prod (q.mcharge a measurable_const measurable_const (Geometric.mconst hf.meas)
    (Geometric.mconst hg.meas) measurable_id') hn hk (ae_of_all _ fun y => ?_)
  obtain ⟨hd,hz⟩ := directed_heat (f:=f) (g:=g) (zero_lt_one.trans ha.1) hh x y
    (hf.nn y) (hg.nn y)
  have hj := plus_nn a hh hf hg x y
  have hb := mark_by_calculus q ha hu hj (D h x f g) hd hz
  refine hb.bigger (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_right (plus_power ha hh hf hg x y) he]

/-- Equation (2.30), with explicit numerical multipliers. -/
theorem compensator_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 128*q.S a h x f g +
      256*Both.cap a * heatPow a h * (A h x f g*q.error a (A h x f g)) :=
  (charge_calculus q ha hh hf hg x).le.trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.charge_calculus
#print axioms Manuscript.Details.compensator_calculus

