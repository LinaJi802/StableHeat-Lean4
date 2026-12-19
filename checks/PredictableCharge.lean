import checks.RayCompensation
import checks.EmptyHeat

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
open SPDE.Dynkin Grid
variable {K : ℝ → ℝ} (q : Jump.Tune)

def heatSurface (K : ℝ → ℝ) (x : ℝ) (s y : ℝ) := heatTest (K s) x y
def priorHeat (K : ℝ → ℝ) (x : ℝ) (X : SPDE.Path Ω) :=
  pastValue (previousEval X (heatSurface K x))

def markHeat (a : ℝ) (K : ℝ → ℝ) (x : ℝ) (u : SPDE.Density Ω) :=
  shock a (heatSurface K x) u

def jumpCharge (a : ℝ) (K : ℝ → ℝ) (x : ℝ) (X Y : SPDE.Path Ω)
    (u v : SPDE.Density Ω) (p : Ω × Mark) :=
  let D := priorHeat K x X p - priorHeat K x Y p
  let A := priorHeat K x X p + priorHeat K x Y p
  let l := markHeat a K x u p
  let r := markHeat a K x v p
  q.rem D A (D+(l-r)) (A+(l+r))

lemma heat_surface_meas (hk : Measurable K) (x) :
    Measurable (Function.uncurry (heatSurface K x)) :=
  by
    unfold Function.uncurry heatSurface heatTest Heat.K
    fun_prop

omit [IsProbabilityMeasure P] in
lemma charge_predictable (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hk : Measurable K) (x) :
    MarkReal ℱ (jumpCharge q a K x X Y u v) := by
  have hs := heat_surface_meas hk x
  have hf := (earlier_eval (hx.segment 0) ha hs).mark
  have hg := (earlier_eval (hy.segment 0) ha hs).mark
  have hu := shock_mark hs hx.predictable a
  have hv := shock_mark hs hy.predictable a
  let _ := pred ℱ
  exact q.mrem (hf.sub hg) (hf.add hg)
    ((hf.sub hg).add (hu.sub hv)) ((hf.add hg).add (hu.add hv))

omit m in
lemma charge_at_density (K : ℝ → ℝ) (x)
    (hf : Represents (preState X (s,w)) (u s w))
    (hg : Represents (preState Y (s,w)) (v s w)) (z : ℝ × ℝ) :
    jumpCharge q a K x X Y u v (w,s,z) = q.charge a (K s) x (u s w) (v s w) z := by
  simp only [jumpCharge,priorHeat,markHeat,previousEval,pastValue,shock_eq,Geometric.hit,
    hf.eval,hg.eval,Jump.Tune.charge,Jump.Tune.localRem,Jump.minus,Jump.plus,
    Bands.A,Bands.D,Bands.av,heatSurface,mul_add,mul_sub,add_mul,sub_mul]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.charge_predictable
#print axioms Manuscript.Details.charge_at_density

