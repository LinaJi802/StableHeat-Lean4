import checks.TimeDistance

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

def profileDiff (μ : SPDE.State) (φ : ℝ → ℝ) (X : Lone T) :=
  pair φ X - timePack T (fun _ => eval μ φ) - (1/2:ℝ) • forward (pair (lap φ) X)

theorem profileDiff_cont (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) :
    Continuous (profileDiff μ φ : Lone T → Timeline T) := by
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  exact ((pair_cont T hφ.meas (HalfLine.supNorm_bound hφ)).sub continuous_const).sub
    ((show Continuous (fun _ : Lone T => (1/2:ℝ)) from continuous_const).smul ((forward_cont hT).comp
      (pair_cont T hφ.lap_continuous.measurable hb)))

lemma prefix_congr (h : f =ᵐ[spanTime T] g) (ht : t ≤ T) :
    (∫ r in Ioc (0:ℝ) t, f r) = ∫ r in Ioc (0:ℝ) t, g r :=
  integral_congr_ae (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht)) h)

lemma profileDiff_ae (μ : SPDE.State) (X : Lone T)
    (hp : ⇑(pair φ X) =ᵐ[spanTime T] f) (hq : ⇑(pair (lap φ) X) =ᵐ[spanTime T] g) :
    ⇑(profileDiff μ φ X) =ᵐ[spanTime T] fun t =>
      f t - eval μ φ - 1/2 * (∫ r in Ioc (0:ℝ) t, g r) := by
  let c := timePack T (fun _ => eval μ φ)
  let d := forward (pair (lap φ) X)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hp,forward_ae (pair (lap φ) X),
    timePack_coe (integrable_const (μ := spanTime T) (eval μ φ)),
    Lp.coeFn_sub (pair φ X) c,Lp.coeFn_smul (1/2:ℝ) d,
    Lp.coeFn_sub (pair φ X - c) ((1/2:ℝ) • d)] with t ht hp' hq' hc hd he hf
  have hx : d t = ∫ r in Ioc (0:ℝ) t, g r := hq'.trans (prefix_congr hq ht.2)
  change c t = _ at hc
  change (pair φ X - c - (1/2:ℝ) • d) t = _
  simp only [hf,Pi.sub_apply,hd,he,Pi.smul_apply,smul_eq_mul,hx,hc,hp']

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.profileDiff_cont
#print axioms Manuscript.Mesh.prefix_congr
#print axioms Manuscript.Mesh.profileDiff_ae

