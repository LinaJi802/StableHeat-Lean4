import checks.FourSquares
import checks.GapCutoff

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}

def tested (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (l : ℝ) (w : Ω) :=
  SPDE.eval (X l w) (rayW E T x l)

omit m in
lemma tested_nn (ha : a ∈ Ioo (1:ℝ) 2) (hl : l < T) :
    0 ≤ tested E T x X l w := eval_nn _ (ray_data ha E x hl).2.nn

omit m in
lemma lifted_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hl : l < T) (ε : ℝ) :
    ε ≤ lifted E T x ε X l w ∧ lifted E T x ε X l w ≤ tested E T x X l w + ε := by
  have hh := ray_data ha E x hl
  refine ⟨le_add_of_nonneg_left (mixed_nn hh.2 _ _),add_le_add_left ?_ _⟩
  exact mul_le_of_le_one_left (eval_nn _ hh.2.nn)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ hh.1.nn)))

omit m in
lemma pair_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hl : l < T) (hr : r < T) (he : 0 < ε)
    (hb : tested E T x X l w ≤ B) (hk : 2*(B+ε) ≤ k)
    (hc : lifted E T x ε X r w ≤ 2*k) :
    (lifted E T x ε X r w - lifted E T x ε X l w)^2 ≤
      2*(expFactor B k)^2 * pairEnergy E T x X w l r := by
  have hn := tested_nn (X := X) (w := w) (x := x) (E := E) ha hl
  have h₁ := (lifted_bounds (X := X) (w := w) (x := x) (E := E) ha hl ε).2
  have h₀ : 0 ≤ k := by linarith
  unfold lifted at hc h₁ ⊢
  rw [add_sub_add_right_eq_sub]
  have hh : rayM E T x X l w ≤ 2*k := by linarith
  have hj : rayM E T x X r w ≤ 2*k := by linarith
  exact metric_sq hn (tested_nn ha hr) (eval_nn _ (ray_data ha E x hr).1.nn) hb h₀ hh hj

omit m in
theorem edge_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hl : l < T) (hr : r < T) (he : 0 < ε)
    (hb : tested E T x X l w ≤ B) (hc : tested E T x Y l w ≤ B) (hk : 2*(B+ε) ≤ k) :
    costEdge (lifted E T x ε X) (lifted E T x ε Y) w l r ≤
      quadCap ε B k * four E T x X Y w l r +
      2*slopeCap ε (B+ε) * excess (total (lifted E T x ε X) (lifted E T x ε Y)) k r w := by
  have h (Q : SPDE.Path Ω) (hs : tested E T x Q l w ≤ B) :
      ε ≤ lifted E T x ε Q l w ∧ lifted E T x ε Q l w ≤ B+ε :=
    ⟨(lifted_bounds ha hl ε).1,(lifted_bounds ha hl ε).2.trans (by gcongr)⟩
  have hx := (he.le.trans (lifted_bounds (X := X) (w := w) (E := E) (x := x) ha hr ε).1)
  have hy := (he.le.trans (lifted_bounds (X := Y) (w := w) (E := E) (x := x) ha hr ε).1)
  have hd : 0 ≤ four E T x X Y w l r := by unfold four pairEnergy sqEdge; positivity
  apply cutoff_gap he (h X hb).1 (h Y hc).1 hx hy (h X hb).2 (h Y hc).2 hd
  intro hh
  rw [four,mul_add]
  exact add_le_add (pair_estimate ha hl hr he hb hk ((le_add_of_nonneg_right hy).trans hh))
    (pair_estimate ha hl hr he hc hk ((le_add_of_nonneg_left hx).trans hh))

end Details

end Manuscript

#print axioms Manuscript.Details.lifted_bounds
#print axioms Manuscript.Details.pair_estimate
#print axioms Manuscript.Details.edge_estimate

