import checks.ScaledJump
import checks.ComparisonLoss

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

omit m in
lemma marked_toll (E : Geometric.Ground a) (T x : ℝ)
    (h₁ : Represents (preState X (s,w)) (u s w))
    (h₂ : Represents (preState Y (s,w)) (v s w)) (z : ℝ × ℝ) :
    markedD E T x 0 X Y u v (w,s,z) = Geometric.toll a (rayV a T x s) (rayW E T x s)
      (u s w) (v s w) z := by
  simp only [markedD,add_zero,priorValue,afterValue,pastValue,previousEval,shock_eq,
    h₁.eval,h₂.eval,Geometric.toll,defect,Geometric.m,coords,spike,Pi.add_apply,Bool.false_eq_true,
    ite_false,ite_true]

lemma clock_charge (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (T x : ℝ) (ht : 0 ≤ t) :
    (∫⁻ s in Ioc 0 t, average P E u v x s (T-s)) =
    (∫⁻ q, ENNReal.ofReal (2 * markedD E T x 0 X Y u v q) ∂roll P a 0 t) := by
  let L := fun q : Ω × Mark => ENNReal.ofReal (2*markedD E T x 0 X Y u v q)
  have hm : Measurable L :=
    (measurable_const.mul (markedD_meas hx hy ha E T x 0).meas).ennreal_ofReal
  let F := fun z : (Ω × ℝ) × ℝ × ℝ => L (z.1.1,z.1.2,z.2)
  have hF : Measurable F := hm.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he : (∫⁻ q, L q ∂roll P a 0 t) =
      ∫⁻ y, ∫⁻ z, F (y,z) ∂marks a ∂clock P 0 t := by
    rw [roll,lintegral_prod _ hm.aemeasurable,clock,
      lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun w => ?_
    rw [ticks]
    exact lintegral_prod (fun z => L (w,z)) (hm.comp (measurable_prodMk_left (x := w))).aemeasurable
  let R := fun y : Ω × ℝ => physical E (T-y.2) x (u y.2 y.1) (v y.2 y.1)
  have hR : Measurable R := mphysical_direct ha E (measurable_const.sub measurable_snd)
    measurable_const (mdensity hx.predictable measurable_snd measurable_fst)
    (mdensity hy.predictable measurable_snd measurable_fst)
  change _ = ∫⁻ q, L q ∂roll P a 0 t
  rw [he]
  refine Eq.trans (lintegral_prod_symm R hR.aemeasurable).symm ?_
  apply lintegral_congr_ae
  filter_upwards [clock_represents (hx.segment t) ha ht,clock_represents (hy.segment t) ha ht]
    with y h₁ h₂
  exact lintegral_congr fun z => congrArg (fun r => ENNReal.ofReal (2*r))
    (marked_toll E T x h₁ h₂ z).symm

end Details

end Manuscript

#print axioms Manuscript.Details.marked_toll
#print axioms Manuscript.Details.clock_charge
