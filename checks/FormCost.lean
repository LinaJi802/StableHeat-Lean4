import checks.GaussianQuadraticForm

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

theorem value_slope (h : H1 f v) :
    ∃ p : graph, ⇑(value p) =ᵐ[m] f ∧ ⇑(slope p) =ᵐ[m] v :=
  ⟨⟨_,as_pair h⟩,entry_ae h.f_mem,entry_ae h.v_mem⟩

theorem value_iff : (∃ p : graph, ⇑(value p) =ᵐ[m] f) ↔ ∃ v, H1 f v := by
  constructor
  · rintro ⟨p,hp⟩
    have hv := form_domain p
    exact ⟨_,⟨hv.f_mem.ae_eq hp,hv.v_mem,weak_congr
      ((gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le hp) .rfl hv.weak⟩⟩
  rintro ⟨v,hv⟩
  obtain ⟨p,hp,_⟩ := value_slope hv
  exact ⟨p,hp⟩

theorem form_cost (hV : Bounded V) (p : graph) :
    bilinear hV p p = cost V (value p) (slope p) := by
  have hv := Lp.memLp (slope p)
  have h₁ := hv.integrable_mul hv
  have h₂ := (product_mem hV (value p)).integrable_mul (Lp.memLp (value p))
  rw [form_eq,scalar .rfl .rfl,scalar (potential_ae hV _) .rfl,cost,
    ← integral_const_mul]
  have e := integral_add' (h₁.const_mul (1/2:ℝ)) h₂
  refine e.symm.trans (integral_congr_ae ?_)
  filter_upwards with t
  simp only [Pi.add_apply,Pi.mul_apply,Form.integrand]
  ring

theorem nonnegative_term (hV : Bounded V) (hn : ∀ t, 0 ≤ V t) (x : Space) :
    0 ≤ inner ℝ (potential hV x) x := by
  rw [scalar (potential_ae hV _) .rfl]
  exact integral_nonneg fun t => by rw [mul_assoc,← sq]; exact mul_nonneg (hn _) (sq_nonneg _)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.value_slope
#print axioms Manuscript.Sobolev.value_iff
#print axioms Manuscript.Sobolev.form_cost
#print axioms Manuscript.Sobolev.nonnegative_term

