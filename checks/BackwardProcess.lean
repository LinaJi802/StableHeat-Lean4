import checks.BackwardIntegralValue
import checks.TransportTrace
import checks.JointTest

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

def backwardValue (a T : ℝ) (q : ℝ → SPDE.State) (f : SPDE.Surface) (r : ℝ) :=
  SPDE.eval (q r) (f r) - SPDE.eval (q 0) (f 0) -
    driftPrimitive q T (SPDE.power a f) r

lemma backward_eq (a : ℝ) (q : ℝ → SPDE.State) (f) (ht : t ∈ Icc (0:ℝ) T) :
    backwardValue a T q f t =
      endpoint q T f 0 t - movingQ q T (SPDE.power a f) 0 t := by
  simp only [backwardValue,endpoint,movingQ,driftPrimitive,trim_eq ht,
    min_eq_left ht.2,min_eq_left (ht.1.trans ht.2)]

lemma backward_path (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    {q : ℝ → SPDE.State} (hq : SPDE.Cad q) (hf : SPDE.Backward a T f)
    (hc : Continuous (uncurry f)) (hb : ∀ r x, |f r x| ≤ B) :
    IsCadlag (fun t => backwardValue a T q f (max t 0)) := by
  have he : Continuous (uncurry (fun t ν => SPDE.eval ν (f t))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact Growth.Sampling.joint_test hc hb
      (continuous_snd.tendsto p) (continuous_fst.tendsto p)
  have hx := (continuous_id'.max (continuous_const (y := (0:ℝ)))).isCadlag.continuous_comp₂ hq he
  have hp : SPDE.Regular T (SPDE.power a f) := by
    obtain ⟨A,hA,hd⟩ := hf.base.bound
    have ha' := (zero_lt_one.trans ha.1).le
    refine ⟨fun r hr => (hf.base.space _ hr).rpow_const (fun _ => .inr ha'),
      fun y => (hf.base.time y).rpow_const (fun _ _ => .inr ha'),
      A^a,rpow_nonneg hA _,fun r hr y => ?_⟩
    rw [SPDE.power,abs_of_nonneg (rpow_nonneg (hf.nonneg _ hr y) _)]
    exact rpow_le_rpow (hf.nonneg _ hr y) ((le_abs_self _).trans (hd r hr _)) ha'
  exact (hx.sub (IsCadlag.const (c := SPDE.eval (q 0) (f 0)))).sub
    ((drift_cont hp hT hq).comp (continuous_id'.max continuous_const)).isCadlag

end Details

end Manuscript

#print axioms Manuscript.Details.backward_eq
#print axioms Manuscript.Details.backward_path

