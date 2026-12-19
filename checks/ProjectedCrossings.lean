import checks.ClockMaxima
import checks.EventProjection
import checks.WeightedSections

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

variable {S : Ω → LogSample} {g : ℝ → LogSample → ℝ → ℝ}
  {l : ℝ} {Y' : Ω × ℝ → ℝ}

lemma crosses_meas [SFinite Q] (d : ℝ)
    (ht : AEMeasurable (fun w => (S w).stop l) Q)
    (hg : Measurable Y')
    (he : ∀ᵐ w ∂Q, ∀ t ∈ Ico (l/2) ((S w).stop l), Y' (w,t) = g l (S w) t)
    (hp : AEMeasurable (fun w => g l (S w) ((S w).stop l)) Q) :
    NullMeasurableSet {w | crosses g l d (S w)} Q := by
  let T := ht.mk _
  let G := hp.mk _
  let F (x : Ω × ℝ) := if x.2 < T x.1 then Y' x else G x.1
  have ht' : Measurable (fun x : Ω × ℝ => T x.1) := ht.measurable_mk.comp measurable_fst
  have hm : Measurable F := Measurable.ite (measurableSet_lt measurable_snd ht') hg
    (hp.measurable_mk.comp measurable_fst)
  let A := {x : Ω × ℝ | x.2 ∈ Icc (l/2) (T x.1) ∧ d < |F x|}
  have ha : MeasurableSet A := ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ht')).inter
    (measurableSet_lt measurable_const ((show Measurable (fun r : ℝ => |r|) by fun_prop).comp hm))
  refine (projection ha).congr ?_
  filter_upwards [ht.ae_eq_mk,hp.ae_eq_mk,he] with w hw h' hh
  have ht' : T w = (S w).stop l := hw.symm
  have hg' : G w = g l (S w) ((S w).stop l) := h'.symm
  change (∃ t, t ∈ Icc (l/2) (T w) ∧ d < |F (w,t)|) ↔ crosses g l d (S w)
  rw [ht']
  apply exists_congr
  intro t
  apply and_congr_right
  intro hj
  have hF : F (w,t) = g l (S w) t := by
    simp only [F,ht']
    rcases hj.2.eq_or_lt with h|h
    · subst t
      simp [hg']
    rw [ite_eq_left h,hh _ ⟨hj.1,h⟩]
  rw [hF]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.crosses_meas

