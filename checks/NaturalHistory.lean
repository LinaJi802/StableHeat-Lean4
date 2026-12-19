import checks.ZoomGain
import checks.SplitByBoundedSums

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

/-- Current states and the complete unaugmented record up to time t.
The endpoint states are included even at irrational times. -/
abbrev Snapshot (I : Type*) := State × State × I
abbrev Archive := Snapshot Record

omit m in
def remember (X Y : Path Ω) (t : ℝ) (F : Ω → I) (w : Ω) : Snapshot I :=
  (X t w,Y t w,F w)

def archive (N : Noise a P ℱ) (X Y : Path Ω) (t : ℝ) : Ω → Archive :=
  remember X Y t (past t ∘ encode N X Y)

def balance (i : Snapshot I) := mass i.1 - mass i.2.1

lemma balance_read : Measurable (balance (I := I)) :=
  (Twin.mass_meas.comp measurable_fst).sub (Twin.mass_meas.comp measurable_snd.fst)

lemma archive_read (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y)
    (ht : 0 ≤ t) : Measurable[ℱ t] (archive N X Y t) :=
  (hx _ ht).prodMk ((hy _ ht).prodMk (past_encode N hx hy ht))

namespace Zoom
variable (D : Zoom a)

theorem given_info (H : Twin N μ η X Y u v) (ht : D.S+D.h ≤ 1)
    (hB : Measurable[ℱ D.S] B) :
    ∀ᵐ i ∂P.map (remember X Y D.S B), Conditioned a
      (branch (D.noise N) (D.path X) (D.path Y) (remember X Y D.S B) i)
      (D.state i.1) (D.state i.2.1) := by
  have hb : Measurable[D.filtration ℱ 0] (remember X Y D.S B) := by
    change Measurable[ℱ (D.clock 0)] _
    rw [D.clock_zero]
    exact (H.high.adapted _ D.hS).prodMk ((H.low.adapted _ D.hS).prodMk hB)
  refine (D.randomTwin H ht).split_by_bands hb (D.state_meas.comp measurable_fst)
    (D.state_meas.comp measurable_snd.fst) ?_ ?_
  · exact .of_forall fun w => by rw [path,D.clock_zero]; rfl
  · exact .of_forall fun w => by rw [path,D.clock_zero]; rfl

theorem given_record (H : Twin N μ η X Y u v) (ht : D.S+D.h ≤ 1) :
    ∀ᵐ i ∂P.map (archive N X Y D.S), Conditioned a
      (branch (D.noise N) (D.path X) (D.path Y) (archive N X Y D.S) i)
      (D.state i.1) (D.state i.2.1) :=
  D.given_info H ht (past_encode N H.high.adapted H.low.adapted D.hS)

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.balance_read
#print axioms StableHeat.Restart.archive_read
#print axioms StableHeat.Restart.Zoom.given_info
#print axioms StableHeat.Restart.Zoom.given_record

