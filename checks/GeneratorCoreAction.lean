import checks.GaussianOperatorGraph
import checks.GaussianPairing

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}

lemma generator_mem (hp : Test φ) :
    MemLp (fun t => - Details.generator φ t) 2 m := by
  have hc := (contDiff_infty_iff_deriv.mp hp.1).2
  have h₁ := hc.continuous
  have h₂ := (contDiff_infty_iff_deriv.mp hc).2.continuous
  refine Continuous.memLp_of_hasCompactSupport (by unfold Details.generator; fun_prop) ?_
  have ha := hp.2.deriv.deriv.mul_right (f' := fun _ => (1/2:ℝ))
  have hb := (hp.2.deriv.mul_left (f := fun x => x)).mul_right (f' := fun _ => (1/2:ℝ))
  convert (ha.sub hb).neg using 1
  ext t
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Details.generator]
  ring

lemma core_by_parts (hp : Test φ) (z : Pair) (hz : inCore z) :
    inner ℝ z.fst (entry (generator_mem hp)) =
      1/2 * inner ℝ z.snd (entry (test_dmem hp)) := by
  obtain ⟨g,hg,he,hd⟩ := hz
  rw [scalar he (entry_ae (generator_mem hp)),scalar hd (entry_ae (test_dmem hp))]
  exact Details.pairing hg.1 hg.2 hp.1

lemma generator_by_parts (hp : Test φ) (p : graph) :
    inner ℝ (entry (generator_mem hp)) (value p) =
      1/2 * inner ℝ (entry (test_dmem hp)) (slope p) := by
  rw [real_inner_comm (value p),real_inner_comm (slope p)]
  let D := {z : Pair | inner ℝ z.fst (entry (generator_mem hp)) =
    1/2 * inner ℝ z.snd (entry (test_dmem hp))}
  have hc : IsClosed D := isClosed_eq
    ((WithLp.continuous_fst 2 Space Space).inner continuous_const)
    (continuous_const.mul ((WithLp.continuous_snd 2 Space Space).inner continuous_const))
  exact closure_minimal (s := (core : Set Pair)) (t := D)
    (fun z hz => core_by_parts hp z hz) hc p.property

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.generator_mem
#print axioms Manuscript.Sobolev.core_by_parts
#print axioms Manuscript.Sobolev.generator_by_parts

