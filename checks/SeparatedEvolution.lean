import checks.WindowBounds

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

structure Separated (ε T : ℝ) {h l : ℝ} (I : Window h l) : Prop where
  he : ε ∈ Ioc (0:ℝ) 1
  hh : ε ≤ h
  hl : l ≤ T
  hr : 1 ≤ I.third

namespace Separated
variable (E : Separated ε T I)

include E in
lemma start : ε ≤ I.s := E.hh.trans I.hs

include E in
lemma finish : ε ≤ I.t := E.start.trans I.st

include E in
lemma room : I.t ≤ T/exp 1 := I.room E.hr E.hl

def middle (M : Model a) (hf : Data f) : GaussianSpace →L[ℝ] GaussianSpace :=
  (model_flow M E.he.1 E.start I.st hf).evolution

def right (M : Model a) (μ : SPDE.State) (x : ℝ) (hf : Data f) : GaussianSpace →L[ℝ] ℝ :=
  (final_flow M E.he.1 E.finish E.room hf).observe μ x

def splice (M : Model a) (μ : SPDE.State) (x : ℝ) (hf : Data f) (hg : Data g) :=
  E.right M μ x hg (E.middle M (hf.add hg) (profileVector a ε I.s f))

lemma middle_bound (M : Model a) (hf : Data f) : ‖E.middle M hf‖ ≤ exp M.fee :=
  DominatedFlow.op_norm _

lemma right_bound (M : Model a) (μ x) (hf : Data f) :
    ‖E.right M μ x hf‖ ≤ SPDE.mass μ*smoothingC a M.fee :=
  FinalFlow.observe_norm _ _ _

lemma composed (M : Model a) (μ x) (hf : Data f) :
    terminal μ a ε T x f = E.right M μ x hf (E.middle M hf (profileVector a ε I.s f)) := by
  rw [middle,canonical_action M E.he E.start I.st hf,right]
  exact (normalized_observation M E.he E.finish E.room hf μ x).symm

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.middle_bound
#print axioms StableHeat.Gap.Separated.right_bound
#print axioms StableHeat.Gap.Separated.composed

