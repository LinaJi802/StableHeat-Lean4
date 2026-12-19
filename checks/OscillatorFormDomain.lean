import checks.GaussianProductRule

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

/-- Lebesgue form domain after multiplying by the square root of the Gaussian density. -/
structure Oscillator (f v : ℝ → ℝ) : Prop where
  base : MemLp f 2 volume
  deriv : MemLp v 2 volume
  moment : MemLp (fun t => t * f t) 2 volume
  weak : Weak f v

lemma push_mem (hf : MemLp f 2 m) : MemLp (gauge f) 2 volume := by
  apply (to_flat_mem (entry hf)).ae_eq
  filter_upwards [entry_vol hf] with t ht
  rw [gauge,gauge,ht]

lemma pull_mem (hf : MemLp f 2 volume) : MemLp (ungauge f) 2 m := by
  let y : Flat := hf.toLp f
  refine (Lp.memLp (U.symm y)).ae_eq ((U_symm_ae y).trans (gauss_event ?_))
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ungauge,ungauge,show y t = f t from ht]

lemma half_mul_mem {ν : Measure ℝ} (h : MemLp (fun t => t * f t) 2 ν) :
    MemLp (fun t => t/2 * f t) 2 ν := by
  refine (h.const_mul (1/2:ℝ)).ae_eq (ae_of_all _ fun _ => ?_)
  ring

lemma h1_moment (hf : H1 f v) : MemLp (fun t => t * f t) 2 m := by
  obtain ⟨p,hp,_⟩ := value_slope hf
  apply (graph_linear p).ae_eq
  filter_upwards [hp] with t ht
  rw [ht]

theorem gauge_domain (hf : H1 f v) : Oscillator (gauge f) (flatDerivative f v) := by
  have hx : MemLp (fun t => t * gauge f t) 2 volume := by
    refine (push_mem (h1_moment hf)).ae_eq (ae_of_all _ fun _ => ?_)
    unfold gauge
    ring
  exact ⟨push_mem hf.f_mem,(push_mem hf.v_mem).sub (half_mul_mem hx),hx,gauge_weak hf⟩

theorem ungauge_domain (hf : Oscillator f v) : H1 (ungauge f) (liftedDerivative f v) := by
  have hx : MemLp (fun t => t * ungauge f t) 2 m := by
    refine (pull_mem hf.moment).ae_eq (ae_of_all _ fun _ => ?_)
    unfold ungauge
    ring
  exact ⟨pull_mem hf.base,(pull_mem hf.deriv).add (half_mul_mem hx),
    ungauge_weak (hf.base.locallyIntegrable (by norm_num))
      (hf.deriv.locallyIntegrable (by norm_num)) hf.weak⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.Oscillator
#print axioms Manuscript.Sobolev.push_mem
#print axioms Manuscript.Sobolev.pull_mem
#print axioms Manuscript.Sobolev.h1_moment
#print axioms Manuscript.Sobolev.gauge_domain
#print axioms Manuscript.Sobolev.ungauge_domain

