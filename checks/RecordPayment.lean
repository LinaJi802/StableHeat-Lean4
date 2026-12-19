import checks.RegularBranch
import StableHeat.Integrals.Approximate

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {F G : Poisson.Field Record} {U : Poisson.Field Ω} {g : Mark → ℝ}
  {D : ℕ → Poisson.Field Record} {C : Record → ℝ} {W : Ω → ℝ}

lemma read_sum {M : Record → Measure Mark} (hm : Measurable M)
    (h : Plan a history.rightCont t s F) (hg : Measurable g) :
    Measurable (fun R => Counting.read (fun p => g p + F R p) (M R)) := by
  induction h generalizing g with
  | zero =>
    simp only [add_zero]
    exact (Counting.mread hg).comp hm
  | @branch r F G A _ hA _ _ ih ik =>
    have he : (fun R => Counting.read (fun p => g p + A.piecewise F G R p) (M R)) =
        A.piecewise (fun R => Counting.read (fun p => g p + F R p) (M R))
          (fun R => Counting.read (fun p => g p + G R p) (M R)) := by
      funext R
      by_cases hr : R ∈ A <;> simp [hr]
    rw [he]
    exact (ih hg).piecewise (history.rightCont.le _ _ hA) (ik hg)
  | @cons r v F h₁ h₂ h₃ f hf _ ih =>
    simp only [← add_assoc]
    exact ih (hg.add hf.meas)

lemma read_plan {M : Record → Measure Mark} (hm : Measurable M)
    (h : Plan a history.rightCont t s F) : Measurable (fun R => Counting.read (F R) (M R)) := by
  simpa only [zero_add] using read_sum hm h (measurable_const (a := (0:ℝ)))

def pay (a : ℝ) (F : Poisson.Field Record) (R : Record) :=
  (∫ p, F R p ∂marks R) - ∫ p, F R p ∂intensity a

lemma mpay (h : Plan a history.rightCont t s F) : Measurable (pay a F) :=
  (read_plan mmarks h).sub (read_plan measurable_const h)

lemma mfinite (a : ℝ) (hm : Measurable (uncurry F)) :
    MeasurableSet {R | Integrable (fun p => toll (F R p)) (intensity a)} := by
  have he : {R | Integrable (fun p => toll (F R p)) (intensity a)} =
      {R | (∫⁻ p, ‖toll (F R p)‖ₑ ∂intensity a) < ∞} := by
    ext R
    have hh : Measurable (fun p => toll (F R p)) :=
      toll_cont.measurable.comp (hm.comp measurable_prodMk_left)
    exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2,
      fun h => ⟨hh.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
  rw [he]
  exact measurableSet_lt (toll_cont.measurable.comp hm).eNorm.lintegral_prod_right' measurable_const

end StableHeat.Restart

#print axioms StableHeat.Restart.read_plan
#print axioms StableHeat.Restart.mpay
#print axioms StableHeat.Restart.mfinite

