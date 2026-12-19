import checks.TimePrimitive

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Joint
variable {φ ψ : ℝ → ℝ} {a c d T s t x y : ℝ} {μ : SPDE.State}
  {X Y : Lone T} {u v : Timeline T} {f g : ℝ → ℝ}

lemma span_mass (hT : 0 ≤ T) : (spanTime T).real univ = T := by
  rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hT]

lemma time_bound (hT : 0 ≤ T) (h : ∀ᵐ t ∂spanTime T, |u t - v t| ≤ c) :
    dist u v ≤ T*c := by
  rw [time_distance,Loeb.delta]
  refine (integral_mono_ae ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs
    (integrable_const c) h).trans_eq ?_
  rw [integral_const,smul_eq_mul,span_mass hT]

def forward (u : Timeline T) := timePack T (accumulate u)

lemma forward_ae (u : Timeline T) :
    ⇑(forward u) =ᵐ[spanTime T] fun t => ∫ r in Ioc (0:ℝ) t, u r := by
  filter_upwards [timePack_coe (accumulate_int u),ae_restrict_mem measurableSet_Ioc]
    with t ht hs
  exact ht.trans (accumulate_eq u hs.2)

lemma forward_dist (hT : 0 ≤ T) (u v : Timeline T) :
    dist (forward u) (forward v) ≤ T * dist u v := by
  apply time_bound hT
  filter_upwards [timePack_coe (accumulate_int u),timePack_coe (accumulate_int v)]
    with t ht ht'
  rw [forward,forward,ht,ht']
  exact accumulate_bound u v t

lemma forward_cont (hT : 0 ≤ T) : Continuous (forward : Timeline T → Timeline T) :=
  (show LipschitzWith ⟨T,hT⟩ (forward : Timeline T → Timeline T) from
    lipschitzWith_iff_dist_le_mul.mpr (forward_dist hT)).continuous

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.span_mass
#print axioms Manuscript.Mesh.time_bound
#print axioms Manuscript.Mesh.forward_ae
#print axioms Manuscript.Mesh.forward_dist
#print axioms Manuscript.Mesh.forward_cont

