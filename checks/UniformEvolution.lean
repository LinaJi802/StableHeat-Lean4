import checks.LinearDuhamel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

namespace Evolution
variable (U : Evolution a L f u)
include U

lemma initial : u 0 = f := by
  ext x
  rw [U.formula]
  simp [J]

lemma abs_le (hb : ∀ x, |f x| ≤ C) (t x) : |u t x| ≤ C := by
  rw [abs_of_nonneg (U.nn t x)]
  exact (U.bound t x).trans ((le_abs_self _).trans (P_bound hb t x))

lemma control (hf : Data f) : Controlled u := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨U.meas,fun _ _ => ⟨C,(abs_nonneg _).trans (hC 0),fun t _ => U.abs_le hC t⟩⟩

lemma cont (S : Setup a L) (hf : Data f) (hc : Continuous f) : Continuous (uncurry u) :=
  continuous_solution hf hc
    (Mix.control_mul (Smoothing.control S.coeff_field) (U.control hf)) U.formula

lemma field (S : Setup a L) (hf : Data f) (hc : Continuous f) : SPDE.Field u := by
  obtain ⟨C,hC⟩ := hf.bound
  exact Mix.field_of_bounded (U.cont S hf hc)
    ⟨C,(abs_nonneg _).trans (hC 0),U.abs_le hC⟩

theorem smooth (S : Setup a L) (hf : RegularStart f g) : SmoothStart u (source a L u) g := by
  have hh := U.field S hf.data hf.continuous
  refine ⟨hh,Mix.source_field S.ha.1 S.field hh (fun t x => (S.positive t x).le),?_,?_⟩
  · rwa [U.initial]
  intro t
  rw [U.initial]
  exact U.formula t

end Evolution

def heatSolution (hf : Data f) (hc : Continuous f) :
    Subheat 1 (fun t => P (t-1) f) where
  heat := free_classical hf.toBB hc 1
  nn _ _ := P_nonneg hf.nn _
  bounded _ _ := by
    obtain ⟨B,hB⟩ := hf.bound
    exact ⟨B,fun t _ x => (le_abs_self _).trans (P_bound hB (t-1) x)⟩
  sub t _ x := (free_residual hf.toBB hc 1 t x).le

theorem Evolution.gaussian (U : Evolution a L f u) (hf : Data f) (hc : Continuous f)
    (hd : d ∈ Ioc (1/4:ℝ) (1/2)) (hD : 0 ≤ D) (hb : ∀ x, f x ≤ D*Linear.E d x)
    (t x) : u t x ≤ D*Linear.E d (x/√(max t 0+1)) := by
  have hw : Width d D (fun r => P (r-1) f) := by
    refine ⟨hd,hD,fun y => ?_⟩
    simpa using hb y
  have ht : 1 ≤ max t 0+1 := le_add_of_nonneg_left (le_max_right _ _)
  have h := (heatSolution hf hc).gaussian hw ht x
  rw [add_sub_cancel_right] at h
  refine (U.bound _ _).trans (le_trans ?_ h)
  rcases le_total t 0 with hl|hl
  · rw [max_eq_right hl,P_nonpos hl,P_nonpos le_rfl]
  rw [max_eq_left hl]

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Evolution.initial
#print axioms Manuscript.LinearEstimate.Evolution.abs_le
#print axioms Manuscript.LinearEstimate.Evolution.control
#print axioms Manuscript.LinearEstimate.Evolution.cont
#print axioms Manuscript.LinearEstimate.Evolution.field
#print axioms Manuscript.LinearEstimate.Evolution.smooth
#print axioms Manuscript.LinearEstimate.heatSolution
#print axioms Manuscript.LinearEstimate.Evolution.gaussian

