import checks.SignedTestShift
import checks.SignedCurveEvaluation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

lemma eval_plusTest (h : SPDE.Regular T f) {r : ℝ} (hr : r ∈ Icc 0 T)
    (μ : SPDE.State) (B : ℝ) :
    SPDE.eval μ (plusTest f B r) = SPDE.eval μ (f r) + SPDE.eval μ (fun _ => B) :=
  eval_add μ (h.bb hr) (Heat.BB.const _)

theorem SignedCurve.shift (h : SignedCurve T f d)
    (hb : ∀ r ∈ Icc (0:ℝ) T, ∀ x, |f r x| ≤ B) :
    SPDE.Curve T (plusTest f B) d := by
  refine ⟨regular_plus h.base _,h.time,(lap_plus f B).symm ▸ h.space,
    fun _ hr => smooth_plus (h.smooth _ hr) _,fun r hr x => ?_,?_⟩
  · unfold plusTest
    linarith only [(abs_le.mp (hb r hr x)).1]
  intro s hs t ht μ
  rw [eval_plusTest h.base ⟨hs,ht.1.trans ht.2⟩,eval_plusTest h.base ⟨hs.trans ht.1,ht.2⟩,
    add_sub_add_right_eq_sub]
  exact h.eval hs ht.1 ht.2 μ

omit m in
lemma source_shift (a u f s t B) :
    (fun w p => movingSource a u (plusTest f B) s t w p +
      -Joint.source a u (fun _ => B) s t w p) = movingSource (Ω := Ω) a u f s t := by
  funext w p
  rw [← source_fixed]
  unfold movingSource plusTest
  split <;> ring

omit m in
lemma output_shift (h : SPDE.Regular T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (X : SPDE.Path Ω) (w : Ω) (d : SPDE.Surface) (B) :
    movingI (SPDE.path X w) T (plusTest f B) d s t +
      -Joint.output X (fun _ => B) s t w =
    movingI (SPDE.path X w) T f d s t := by
  rw [movingI,movingI,lap_plus,change,change,min_eq_left ht,min_eq_left (hst.trans ht)]
  rw [eval_plusTest h ⟨hs,hst.trans ht⟩,eval_plusTest h ⟨hs.trans hst,ht⟩]
  simp only [SPDE.path,Joint.output,drift]
  have he (r : ℝ) : SPDE.eval (X r w) (lap (fun _ => B)) = 0 := by simp [SPDE.eval,lap]
  simp_rw [he,integral_zero]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.SignedCurve.shift
#print axioms Manuscript.Details.source_shift
#print axioms Manuscript.Details.output_shift

