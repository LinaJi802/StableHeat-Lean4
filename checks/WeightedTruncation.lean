import checks.LargeParameterBox
import StableHeat.Rectangles.Tail

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h c R τ ε : ℝ}

def outlier (P : Measure Ω) (w : Density Ω) (t x L D : ℝ) :=
  ∫ ω in {ω | D < L*w t ω x}, bump (L * w t ω x) ∂P

lemma weighted_integrable (S : Solution N μ X w) (hL : 0 < L) (t x) :
    Integrable (fun ω => bump (L * w t ω x)) P := by
  have hm := S.predictable.sample t x
  apply Integrable.of_bound (show Measurable (fun ω => bump (L * w t ω x)) by
    unfold bump; fun_prop).aestronglyMeasurable 1
  filter_upwards with ω
  have h := bump_bd (mul_nonneg hL.le (S.nonneg t ω x))
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

lemma outlier_bound (S : Solution N μ X w) (hL : 0 < L) (hc : 0 < c) (t x) :
    outlier P w t x L (16/c) ≤ c *
      ∫ ω in {ω | 0 < w t ω x}, exp (-(L/2*w t ω x)) ∂P := by
  let A := {ω | 16/c < L*w t ω x}
  let B := {ω | 0 < w t ω x}
  have h : A ⊆ B := by
    intro ω hω
    exact pos_of_mul_pos_right ((show 0 < 16/c by positivity).trans hω) hL.le
  have hi := density_exp_int S (half_pos hL).le t x
  have ha : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.mul (S.predictable.sample t x))
  apply le_trans _ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun _ => (exp_pos _).le) (Eventually.of_forall h)) hc.le)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (weighted_integrable S hL t x).integrableOn
    (hi.integrableOn.const_mul _) ha fun ω hω => ?_
  rw [div_mul_eq_mul_div]
  exact bump_tail hc (mul_nonneg hL.le (S.nonneg t ω x)) (fun hw => (not_le.mpr hω) hw.2)

lemma weighted_truncation (S : Solution N μ X w) (hL : 0 < L) (t x D) :
    weightedPoint P w t x L ≤ P.real {ω | w t ω x ∈ Ioc 0 (D/L)} + outlier P w t x L D := by
  let A := {ω | D < L*w t ω x}
  let B := {ω | w t ω x ∈ Ioc 0 (D/L)}
  let F := fun ω => bump (L * w t ω x)
  have hF := weighted_integrable S hL t x
  have hm := S.predictable.sample t x
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.mul hm)
  have hB : MeasurableSet B := hm measurableSet_Ioc
  have he : P.real B = ∫ ω, B.indicator (fun _ => (1:ℝ)) ω ∂P := by
    rw [integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one]
  change (∫ ω, F ω ∂P) ≤ P.real B + ∫ ω in A, F ω ∂P
  rw [he,← integral_indicator hA,← integral_add ((integrable_const _).indicator hB)
    (hF.indicator hA)]
  refine integral_mono hF (((integrable_const _).indicator hB).add (hF.indicator hA)) fun ω => ?_
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_left (indicator_nonneg (by intro _ _; exact zero_le_one) _)
  rw [indicator_of_notMem h,add_zero]
  rcases (S.nonneg t ω x).eq_or_lt with hz|hz
  · have hh : F ω = 0 := by simp [F,bump,← hz]
    rw [hh]; exact indicator_nonneg (by intro _ _; exact zero_le_one) _
  have hb : ω ∈ B := ⟨hz,(le_div_iff₀ hL).mpr (by rw [mul_comm]; exact le_of_not_gt h)⟩
  rw [indicator_of_mem hb]
  exact (bump_bd (mul_pos hL hz).le).2

end StableHeat.Mix

#print axioms StableHeat.Mix.weighted_integrable
#print axioms StableHeat.Mix.outlier_bound
#print axioms StableHeat.Mix.weighted_truncation

