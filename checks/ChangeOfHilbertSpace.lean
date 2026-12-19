import checks.GaussianGaugeNorm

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

lemma vol_event {φ ψ : ℝ → ℝ} (e : φ =ᵐ[m] ψ) : φ =ᵐ[volume] ψ :=
  (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le e

lemma gauss_event {φ ψ : ℝ → ℝ} (e : φ =ᵐ[volume] ψ) : φ =ᵐ[m] ψ :=
  (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le e

lemma flat_scalar {u v : Flat} (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) :
    inner ℝ u v = ∫ t, f t * g t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with t ht ht'
  rw [Real.inner_apply,ht,ht',mul_comm]

lemma to_flat_mem (x : Space) : MemLp (gauge x) 2 volume :=
  (gauge_mem_iff (Lp.stronglyMeasurable x).measurable).mpr (Lp.memLp x)

def toFlat (x : Space) : Flat := (to_flat_mem x).toLp _
lemma toFlat_ae (x : Space) : ⇑(toFlat x) =ᵐ[volume] gauge x := (to_flat_mem x).coeFn_toLp

def push : Space →ₗᵢ[ℝ] Flat where
  toFun := toFlat
  map_add' x y := by
    apply Lp.ext
    filter_upwards [toFlat_ae (x+y),vol_event (Lp.coeFn_add x y),
      Lp.coeFn_add (toFlat x) (toFlat y),toFlat_ae x,toFlat_ae y] with t h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₃,Pi.add_apply,h₄,h₅,gauge,h₂,mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [toFlat_ae (c • x),vol_event (Lp.coeFn_smul c x),Lp.coeFn_smul c (toFlat x),
      toFlat_ae x] with t h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₃,Pi.smul_apply,smul_eq_mul,h₄,gauge,h₂,mul_left_comm]
  norm_map' x := by
    have h : ‖toFlat x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
        flat_scalar (toFlat_ae x) (toFlat_ae x),gauge_inner,scalar .rfl .rfl]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.vol_event
#print axioms Manuscript.Sobolev.gauss_event
#print axioms Manuscript.Sobolev.flat_scalar
#print axioms Manuscript.Sobolev.toFlat_ae
#print axioms Manuscript.Sobolev.push

