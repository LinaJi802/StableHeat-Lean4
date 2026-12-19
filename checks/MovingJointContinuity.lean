import checks.MovingEvaluationBound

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

def movingValue (T : ℝ) (f : SPDE.Surface) (r : ℝ) (ν : SPDE.State) :=
  SPDE.eval ν (f (trimTime T r))

lemma SignedCurve.joint (h : SignedCurve T f d) (hT : 0 ≤ T) :
    Continuous (uncurry (movingValue T f)) := by
  obtain ⟨A,_,ha⟩ := h.base.bound
  obtain ⟨B,_,hb⟩ := h.time.bound
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,ν⟩
  let z := (t,ν)
  let b := fun p : ℝ × SPDE.State => |trimTime T p.1 - trimTime T t| * (B*mass p.2)
  have hc : Continuous b :=
    (((trim_cont T).comp continuous_fst).sub continuous_const).abs.mul
      (continuous_const.mul (mass_cont.comp continuous_snd))
  have hb' : Tendsto b (𝓝 z) (𝓝 0) := by
    have hh := hc.tendsto z
    rwa [show b z = 0 by simp [b,z]] at hh
  have hi : Tendsto (fun p : ℝ × SPDE.State => movingValue T f p.1 p.2 -
      movingValue T f t p.2) (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun p => ?_) hb'
    rw [Real.norm_eq_abs]
    exact h.lip hb (trim_mem hT _) (trim_mem hT _) p.2
  have hx : Continuous (fun p : ℝ × SPDE.State => movingValue T f t p.2) :=
    (eval_continuous (h.base.space _ (trim_mem hT t)) (ha _ (trim_mem hT t))).comp continuous_snd
  have he := hi.add (hx.tendsto z)
  simp only [sub_add_cancel,zero_add] at he
  exact he

lemma SignedCurve.path (h : SignedCurve T f d) (hT : 0 ≤ T)
    {q : ℝ → SPDE.State} (hq : SPDE.Cad q) :
    IsCadlag (fun t => movingValue T f t (q (max t 0))) :=
  continuous_id.isCadlag.continuous_comp₂ hq (h.joint hT)

end Details

end Manuscript

#print axioms Manuscript.Details.SignedCurve.joint
#print axioms Manuscript.Details.SignedCurve.path

