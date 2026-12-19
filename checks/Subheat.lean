import checks.FreeHeatClassical
import checks.ContactMinorant

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
/-- All derivatives are interior. The strip bound includes the starting time. -/
structure Subheat (s : ℝ) (u : SpaceTime) where
  heat : ClassicalHeat s u
  nn : ∀ t ≥ s, ∀ x, 0 ≤ u t x
  bounded : UpperOnStrips s u
  sub : ∀ t > s, ∀ x, heat.residual t x ≤ 0

namespace Subheat

variable (U : Subheat s u)

def restrict (hr : s ≤ r) : Subheat r u where
  heat := {
    X := U.heat.X
    XX := U.heat.XX
    T := U.heat.T
    cont := U.heat.cont.mono (fun _ h => ⟨hr.trans h.1,h.2⟩)
    dx := fun t ht => U.heat.dx t (hr.trans_lt ht)
    dxx := fun t ht => U.heat.dxx t (hr.trans_lt ht)
    dt := fun t ht => U.heat.dt t (hr.trans_lt ht) }
  nn := fun t ht => U.nn _ (hr.trans ht)
  bounded := by
    intro t ht
    obtain ⟨C,hC⟩ := U.bounded t (hr.trans ht)
    exact ⟨C,fun v hv => hC _ ⟨hr.trans hv.1,hv.2⟩⟩
  sub := fun t ht => U.sub _ (hr.trans_lt ht)

include U

lemma data (ht : s ≤ t) : Data (u t) := by
  obtain ⟨C,hC⟩ := U.bounded t ht
  have hc : Continuous (u t) :=
    U.heat.cont.comp_continuous (f := fun x => (t,x)) (by fun_prop)
      (fun x => ⟨ht,mem_univ _⟩)
  exact ⟨BB.of_nonneg hc.measurable (U.nn t ht) (hC _ ⟨ht,le_rfl⟩),U.nn t ht⟩

lemma spatial (ht : s ≤ t) : Continuous (u t) :=
  U.heat.cont.comp_continuous (f := fun x => (t,x)) (by fun_prop)
    (fun x => ⟨ht,mem_univ _⟩)

theorem free (ht : s ≤ t) (x) : u t x ≤ P (t-s) (u s) x := by
  have hd := U.data le_rfl
  let F := free_classical hd.toBB (U.spatial le_rfl) s
  refine U.heat.compare F U.bounded (fun _ _ => P_nonneg hd.nn _) (fun y => by simp)
    (K₀:=fun _ _ => 0) (fun _ _ _ => le_rfl)
    (by simpa using U.sub) ?_ ht x
  intro r _ y
  rw [zero_mul,neg_zero,show F.residual r y = 0 from free_residual _ _ _ _ _]

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Subheat
#print axioms Manuscript.LinearEstimate.Subheat.restrict
#print axioms Manuscript.LinearEstimate.Subheat.data
#print axioms Manuscript.LinearEstimate.Subheat.spatial
#print axioms Manuscript.LinearEstimate.Subheat.free

