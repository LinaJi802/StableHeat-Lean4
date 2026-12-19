import checks.BorelSlice
import StableHeat.Paper.Mass

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

namespace Side
variable (j : Side) {Q : Measure Record}

def field : Density Record := readField j.seen

lemma field_pred : Predictable history.rightCont j.field :=
  readField_pred fun t _ => j.mseen t

def live (Q : Measure Record) : Path (Aug Q) := fun t R => j.trace t (forget Q R)
def liquid (Q : Measure Record) : Density (Aug Q) := fun t R => j.field t (forget Q R)

lemma liquid_pred (Q : Measure Record) : Predictable (stage Q) (j.liquid Q) :=
  readField_pred (X := fun t R => j.seen t (forget Q R))
    (fun t _ => (j.mseen _).comp (augment_adapted Q history.rightCont t))

lemma live_obs (hw : ∀ᵐ R ∂Q, works (j.view R)) : Observed (stage Q) (j.live Q) := by
  intro t _ A hA
  refine ⟨_,j.mseen t hA,?_⟩
  filter_upwards [hw] with R hR
  change j.trace t R ∈ A ↔ j.seen t R ∈ A
  rw [j.seen_eq hR]

lemma live_cadlag (Q : Measure Record) (R : Aug Q) :
    IsCadlag (fun t => j.live Q (max t 0) R) :=
  clip_cadlag (readState_cadlag _)

/-- Conditions on the raw Borel record, prior to completing the law. -/
structure Regular (T : ℝ) (Q : Measure Record) : Prop where
  works : ∀ᵐ R ∂Q, Restart.works (j.view R)
  represents : ∀ᵐ p ∂Q.prod (volume.restrict (Ioi (0:ℝ))), Represents T j.trace j.field p

theorem process [IsProbabilityMeasure Q] (hw : j.Regular T Q)
    (hi : ∀ᵐ R ∂Q, j.trace 0 R = μ) :
    Paper.ProcessOn Q.completion (stage Q) μ (j.live Q) (j.liquid Q) T := by
  refine ⟨j.live_obs hw.works,ae_of_all _ (j.live_cadlag Q),hi,?_,j.liquid_pred Q,?_⟩
  · exact fun t R y => readField_nn j.seen t (forget Q R) y
  exact ((completion_preserves Q).prod (MeasurePreserving.id
    (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae hw.represents
end Side

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.liquid_pred
#print axioms StableHeat.Restart.Side.live_obs
#print axioms StableHeat.Restart.Side.process

