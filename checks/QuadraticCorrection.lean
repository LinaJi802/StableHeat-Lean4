import checks.Subheat

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
namespace Subheat
variable (U : Subheat s u)
include U

lemma corrected (hB : 0 ≤ B)
    (h : ∀ t > s, ∀ y, U.heat.residual t y ≤ B*((y-x)^2+(t-s))-c)
    (ht : s ≤ t) (y) :
    u t y ≤ P (t-s) (u s) y + barrier s x B c t y := by
  have hd := U.data le_rfl
  let F := free_classical hd.toBB (U.spatial le_rfl) s
  let E := F.add (polynomial s x B c)
  apply sub_nonpos.mp
  refine (U.heat.sub E).maximum ?_ ?_ ?_ ht y
  · intro T hT
    obtain ⟨A,hA⟩ := U.bounded T hT
    refine ⟨A+(T-s)*|c|,fun r hr z => ?_⟩
    dsimp only
    linarith only [hA r hr z, P_nonneg hd.nn (r-s) z,
      polynomial_bound (x:=x) (c:=c) hr.1 hr.2 hB z]
  · intro z
    simp [barrier]
  intro r hr z _
  have hh : E.residual r z = B*((z-x)^2+(r-s))-c := by
    rw [show E = F.add (polynomial s x B c) from rfl,
      ClassicalHeat.residual_add,polynomial_residual]
    rw [show F.residual r z = 0 from free_residual _ _ _ _ _,zero_add]
  have he : (U.heat.sub E).residual r z = U.heat.residual r z - E.residual r z := by
    simp only [ClassicalHeat.residual,ClassicalHeat.sub]
    ring
  rw [he,hh]
  exact sub_nonpos.mpr (h r hr z)

/-- A local continuous sink gives a pointwise first-order loss, with a
quadratic remainder. No bound on derivatives of the subsolution is needed. -/
theorem local_sink (hk : ContinuousWithinAt (uncurry k) (Ici s ×ˢ univ) (s,x))
    (hn : ∀ t ≥ s, ∀ y, 0 ≤ k t y) (hc : c < k s x)
    (h : ∀ t > s, ∀ y, U.heat.residual t y ≤ -k t y) :
    ∃ B ≥ (0:ℝ), ∀ t > s, c - B*(t-s) ≤ (P (t-s) (u s) x - u t x)/(t-s) := by
  obtain ⟨B,hB,h'⟩ := local_minorant hk hn hc
  refine ⟨B,hB,fun t ht => (le_div_iff₀ (sub_pos.mpr ht)).mpr ?_⟩
  have hv := U.corrected (c:=c) (x:=x) hB
    (fun r hr y => by linarith only [h r hr y,h' r hr.le y]) ht.le x
  unfold barrier at hv
  linarith only [hv]

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Subheat.corrected
#print axioms Manuscript.LinearEstimate.Subheat.local_sink

