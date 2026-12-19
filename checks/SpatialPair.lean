import checks.ProjectedLaw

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

def pairPoint (φ : ℝ → ℝ) (X : Lone T) (t : ℝ) :=
  ∫ x, X (t,x) * φ x

def pair (φ : ℝ → ℝ) (X : Lone T) : Timeline T := timePack T (pairPoint φ X)

lemma test_integrable (X : Lone T) (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ c) :
    Integrable (fun z => X z * φ z.2) (strip T) :=
  (L1.integrable_coeFn X).mul_bdd (hm.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z.2))

lemma pair_ae (X : Lone T) (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ c) :
    ⇑(pair φ X) =ᵐ[spanTime T] pairPoint φ X :=
  timePack_coe (test_integrable X hm hb).integral_prod_left

lemma pair_bound (X Y : Lone T) (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ c) :
    dist (pair φ X) (pair φ Y) ≤ c * dist X Y := by
  have hx := test_integrable X hm hb
  have hy := test_integrable Y hm hb
  have hi := (hx.sub hy).abs
  have hd := ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs
  rw [time_distance,distance_formula,Loeb.delta,Loeb.delta,← integral_const_mul]
  refine le_trans (b := ∫ z, |X z * φ z.2 - Y z * φ z.2| ∂strip T) ?_
    (integral_mono hi (hd.const_mul _) ?_)
  · refine le_trans ?_ (integral_prod _ hi).symm.le
    refine integral_mono_ae
      ((L1.integrable_coeFn (pair φ X)).sub (L1.integrable_coeFn (pair φ Y))).abs hi.integral_prod_left ?_
    filter_upwards [pair_ae X hm hb,pair_ae Y hm hb,hx.prod_right_ae,hy.prod_right_ae]
      with t ht ht' h₁ h₂
    simp only [ht,ht',pairPoint,Pi.sub_apply]
    refine (integral_sub h₁ h₂).symm ▸ ?_
    exact abs_integral_le_integral_abs
  intro z
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

lemma pair_cont (T) (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ c) :
    Continuous (pair φ : Lone T → Timeline T) :=
  (show LipschitzWith ⟨c,(abs_nonneg _).trans (hb 0)⟩ (pair φ : Lone T → Timeline T) from
    lipschitzWith_iff_dist_le_mul.mpr fun X Y => pair_bound X Y hm hb).continuous

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.test_integrable
#print axioms Manuscript.Mesh.pair_ae
#print axioms Manuscript.Mesh.pair_bound
#print axioms Manuscript.Mesh.pair_cont

