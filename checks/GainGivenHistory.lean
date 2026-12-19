import checks.ConditionalPayout
import checks.RatioExpectation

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
variable {b L R : ℝ} {A : Set Ω}

/-- The conditional expectation under Q is obtained by dividing the
one-step weighted gain under the corresponding conditional P-law by
the scaled initial difference. -/
theorem gain_given_info (q : Share H m₀) (ht : D.S+D.h ≤ 1)
    (hg : IntervalRule a R L b d) (hB : Measurable[ℱ D.S] B) :
    letI := q.prob
    ∀ᵐ i ∂(Q₀).map (remember X Y D.S B),
      Admissible d R (D.state i.1) (D.state i.2.1) →
      L ≤ ∫ r, logFromRecord b r ∂condDistrib (D.fragment N X Y)
        (remember X Y D.S B) Q₀ i := by
  have := q.prob
  have hb : Measurable[ℱ D.S] (remember X Y D.S B) :=
    (H.high.adapted _ D.hS).prodMk ((H.low.adapted _ D.hS).prodMk hB)
  have ha : (Q₀).map (remember X Y D.S B) ≪ P.map (remember X Y D.S B) := by
    rw [observation_law q ⟨D.hS,(le_add_of_nonneg_right D.hh.le).trans ht⟩
      hb balance_read EventuallyEq.rfl]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [D.law_given_info q ht hB,ha.ae_le
    (D.payout_on_record H ht (hb.mono (ℱ.le _) le_rfl) b)] with i hi hv he
  rw [hi.2.2,D.payout_integral hi.2.1 hv,le_div_iff₀ (mul_pos D.weight_pos hi.2.1)]
  have h := hg.gain hi.1 he
  rw [D.state_mass,D.state_mass,← mul_sub] at h
  exact h
end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.gain_given_info

