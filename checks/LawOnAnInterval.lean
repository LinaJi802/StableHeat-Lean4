import checks.EndOfRecord

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

namespace Zoom
variable (D : Zoom a)

/-- Disintegrate the scaled equation at an uncompleted history and
identify the conditional law for the change from P to Q on [S,S+h].
The numerator is read on the conditional sample, the denominator on
the given record. -/
theorem law_given_info (q : Share H m₀) (ht : D.S+D.h ≤ 1)
    (hB : Measurable[ℱ D.S] B) :
    letI := q.prob
    ∀ᵐ i ∂(Q₀).map (remember X Y D.S B),
      let K := branch (D.noise N) (D.path X) (D.path Y) (remember X Y D.S B) i
      Conditioned a K (D.state i.1) (D.state i.2.1) ∧ 0 < balance i ∧
      condDistrib (D.fragment N X Y) (remember X Y D.S B) Q₀ i =
        (K.map (past 1)).withDensity (fun R => ENNReal.ofReal (D.lastBalance R / balance i)) := by
  have := q.prob
  have ht' : D.S ≤ D.S+D.h := le_add_of_nonneg_right D.hh.le
  have hb : Measurable[ℱ D.S] (remember X Y D.S B) :=
    (H.high.adapted _ D.hS).prodMk ((H.low.adapted _ D.hS).prodMk hB)
  have ha : (Q₀).map (remember X Y D.S B) ≪ P.map (remember X Y D.S B) := by
    rw [observation_law q ⟨D.hS,ht'.trans ht⟩ hb balance_read EventuallyEq.rfl]
    exact withDensity_absolutelyContinuous _ _
  have hv := mencode (D.noise N) (D.observed H.high.adapted) (D.observed H.low.adapted)
  have hc := condDistrib_comp (μ := P) (hb.mono (ℱ.le _) le_rfl).aemeasurable
    hv.aemeasurable (mpast 1)
  filter_upwards [ha.ae_le (D.given_info H ht hB),ha.ae_le hc,
    conditional_capital q D.hS ht' ht hb (D.fragment_read H) balance_read
      D.lastBalance_read EventuallyEq.rfl (EventuallyEq.of_eq (D.fragment_last N X Y))]
    with i hi he hr
  rw [Kernel.map_apply _ (mpast 1)] at he
  refine ⟨hi,hr.1,hr.2.trans ?_⟩
  exact congrArg (fun U : Measure Record =>
    U.withDensity (fun R => ENNReal.ofReal (D.lastBalance R / balance i))) he

/-- Disintegrate the scaled equation at an uncompleted history and
identify the conditional law for the change from P to Q on [S,S+h].
The numerator is read on the conditional sample, the denominator on
the given record. -/
theorem conditional_laws (q : Share H m₀) (ht : D.S+D.h ≤ 1) :
    letI := q.prob
    ∀ᵐ i ∂(Q₀).map (archive N X Y D.S),
      let K := branch (D.noise N) (D.path X) (D.path Y) (archive N X Y D.S) i
      Conditioned a K (D.state i.1) (D.state i.2.1) ∧ 0 < balance i ∧
      condDistrib (D.fragment N X Y) (archive N X Y D.S) Q₀ i =
        (K.map (past 1)).withDensity (fun R => ENNReal.ofReal (D.lastBalance R / balance i)) :=
  D.law_given_info q ht (past_encode N H.high.adapted H.low.adapted D.hS)

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.law_given_info
#print axioms StableHeat.Restart.Zoom.conditional_laws

