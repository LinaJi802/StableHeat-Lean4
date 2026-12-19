import checks.TwoCurvesPause
import checks.JointSuccessChain

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

variable {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {U₁ U₂ : Λ → States}
  {x₁ x₂ R : Λ → ℝ}

lemma above_rat {z : WithTop ℝ} : ↑t < z ↔ ∃ p : ℚ, t < (p:ℝ) ∧ ¬ z < ↑(p:ℝ) := by
  constructor
  · intro h
    rcases eq_or_ne z ⊤ with hz|hz
    · obtain ⟨p,hp⟩ := exists_rat_gt t
      exact ⟨p,hp,by rw [hz];exact not_lt.mpr le_top⟩
    lift z to ℝ using hz
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (WithTop.coe_lt_coe.mp h)
    exact ⟨p,hp,not_lt.mpr (WithTop.coe_le_coe.mpr hp'.le)⟩
  rintro ⟨p,hp,hp'⟩
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hp) (le_of_not_gt hp')

lemma alarm_read {V : Λ → ℝ → World → ℝ} (t : ℝ)
    (hm : ∀ q : ℚ, Measurable (fun l => V l q (W l))) :
    MeasurableSet {l | ↑t < alarm (V l) (W l)} := by
  have hl (p : ℚ) : MeasurableSet {l | alarm (V l) (W l) < ↑(p:ℝ)} := by
    have he : {l | alarm (V l) (W l) < ↑(p:ℝ)} =
        ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q:ℝ) ∧ (q:ℝ) < (p:ℝ)), {l | 0 < V l q (W l)} := by
      ext l
      simp only [mem_ofPred_eq,mem_iUnion,exists_prop,alarm_lt,and_assoc]
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hm q)
  have he : {l | ↑t < alarm (V l) (W l)} =
      ⋃ p : ℚ, ⋃ (_ : t < (p:ℝ)), {l | alarm (V l) (W l) < ↑(p:ℝ)}ᶜ := by
    ext l
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,exists_prop,above_rat]
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => (hl p).compl

lemma lenses_alive (a d r t) (hu : Measurable U₁) (hv : Measurable U₂)
    (hx : Measurable x₁) (hy : Measurable x₂) (hw : Measurable W) :
    MeasurableSet {l | W l ∈ running (pairExit a d (U₁ l) (U₂ l)
      (lens r (x₁ l)) (lens r (x₂ l))) t} := by
  unfold running pairExit
  simp only [mem_ofPred_eq]
  refine alarm_read (V := fun l => worse a d (U₁ l) (U₂ l) (lens r (x₁ l)) (lens r (x₂ l)))
    (W := W) t fun q => ?_
  have he := mwalk a d hu hw (measurable_const (a := (q:ℝ)))
  have he' := mwalk a d hv hw (measurable_const (a := (q:ℝ)))
  exact ((mnet he).sub (measurable_const.mul (mlocalTest _ he hx))).max
    ((mnet he').sub (measurable_const.mul (mlocalTest _ he' hy)))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.above_rat
#print axioms StableHeat.Cut.Concentration.alarm_read
#print axioms StableHeat.Cut.Concentration.lenses_alive

