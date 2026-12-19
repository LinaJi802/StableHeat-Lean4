import checks.WeakDerivativeProducts
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
abbrev Space := Lp ℝ 2 m
abbrev Pair := WithLp 2 (Space × Space)

def entry (hf : MemLp f 2 m) : Space := hf.toLp f

lemma entry_ae (hf : MemLp f 2 m) : ⇑(entry hf) =ᵐ[m] f := hf.coeFn_toLp

lemma entry_vol (hf : MemLp f 2 m) : ⇑(entry hf) =ᵐ[volume] f :=
  (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le (entry_ae hf)

lemma scalar {x y : Space} (hx : ⇑x =ᵐ[m] f) (hy : ⇑y =ᵐ[m] g) :
    inner ℝ x y = ∫ t, f t * g t ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with t ht ht'
  rw [Real.inner_apply,ht,ht',mul_comm]

def inCore (z : Pair) : Prop :=
  ∃ φ : ℝ → ℝ, Test φ ∧ ⇑z.fst =ᵐ[m] φ ∧ ⇑z.snd =ᵐ[m] deriv φ

lemma test_mem (hφ : Test φ) : MemLp φ 2 m := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

lemma test_dmem (hφ : Test φ) : MemLp (deriv φ) 2 m :=
  (contDiff_infty_iff_deriv.mp hφ.1).2.continuous.memLp_of_hasCompactSupport hφ.2.deriv

def corePair (hφ : Test φ) : Pair :=
  WithLp.toLp 2 (entry (test_mem hφ),entry (test_dmem hφ))

lemma corePair_mem (hφ : Test φ) : inCore (corePair hφ) :=
  ⟨φ,hφ,entry_ae (test_mem hφ),entry_ae (test_dmem hφ)⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.entry_ae
#print axioms Manuscript.Sobolev.entry_vol
#print axioms Manuscript.Sobolev.scalar
#print axioms Manuscript.Sobolev.corePair_mem

