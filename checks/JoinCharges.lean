import checks.JoinedDerivative

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap

/-- Each derivative drop contributes half its size times the Gaussian
density and the test value at that join. -/
theorem charges (ht : p.Admissible f u) :
    p.pairing p.well f u =
      Z*weight p.b*p.drop/2 * f p.b + Z*weight p.b*p.drop/2 * f (-p.b) := by
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  have hc : ContinuousOn (fun z => weight z*p.v z*avg f z) (Icc 0 p.b) :=
    (hw.continuousOn.mul p.cv).mul ht.inner
  have hₒ : ContinuousWithinAt (fun z => weight z*(p.c*dpoly z)*avg f z) (Ici p.b) p.b :=
    ((hw.continuousAt.mul (p.outer_equation p.b).2.continuousAt).continuousWithinAt).mul ht.outer
  have he := folded_integral p.hb (p.balance_mem ht.fm ht.um) hc
    (fun _ h => p.d_inner ht h) hₒ (fun _ h => p.d_outer ht h) (p.no_charge_at_infinity ht.fm)
  rw [p.pairing_eq ht.fm ht.um,he,p.v₀]
  unfold avg drop
  ring

theorem cost_at_one :
    cost p.well p.test p.slope - normSq p.test = Z*weight p.b*p.drop*p.g p.b := by
  have h := p.charges p.self_test
  obtain ⟨e,d,_⟩ := p.inside ⟨p.hb.le,le_rfl⟩
  simp only [pairing,dot,cross,e,d,← sq] at h
  rw [cost,normSq]
  exact h.trans (by ring)

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.charges
#print axioms Manuscript.Enclosure.Patch.cost_at_one
