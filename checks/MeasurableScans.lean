import checks.RecoverFirst
import StableHeat.Restart.Parameters
import StableHeat.Atoms.Flow

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
/-- The region F is recorded even if a mark adds no mass. All the other
    recorded marks are determined by the cutoff. -/
def ask (a d s : ℝ) (ν : State) (p : Mark) :=
  jump a d p.2.2 (seed a d ν (p.1-s) p.2.1)

def propose (a d : ℝ) (F : Set Mark) (s : ℝ) (ν : State) : Set Mark :=
  {p | s < p.1 ∧ (p ∈ F ∨ 0 < ask a d s ν p)}

def actual (a d : ℝ) (F : Set Mark) (μ : State) (w : World) : Set Mark :=
  {p | p ∈ F ∨ 0 < bill a d μ w p}

variable {E : Type*} [MeasurableSpace E] {σ δ : E → ℝ} {V : E → State}
  {W : E → World} {Z : E → Mark}

lemma ask_meas (a) (hδ : Measurable δ) (hσ : Measurable σ) (hv : Measurable V) (hz : Measurable Z) :
    Measurable (fun e => ask a (δ e) (σ e) (V e) (Z e)) := by
  have hj : ∀ u : E → ℝ≥0∞, Measurable u →
      Measurable (fun e => jump a (δ e) (Z e).2.2 (u e)) := by
    intro u hu
    unfold jump
    fun_prop
  refine hj _ ?_
  have ht := hz.fst.sub hσ
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    ((show Measurable (fun e => survival a (δ e) ((Z e).1-σ e)) by unfold survival kill; fun_prop).mul
      (Physical.mM hv ht hz.snd.fst).ennreal_ofReal) measurable_const

lemma propose_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hσ : Measurable σ)
    (hv : Measurable V) (hz : Measurable Z) :
    MeasurableSet {e | Z e ∈ propose a (δ e) F (σ e) (V e)} :=
  (measurableSet_lt hσ hz.fst).inter
    ((hz hf).union (measurableSet_lt measurable_const (ask_meas a hδ hσ hv hz)))

lemma scans_of {G : E → Set Mark} (hw : Measurable W)
    (hg : MeasurableSet {z : E × Mark | z.2 ∈ G z.1}) :
    Measurable (fun e => scans (G e) (N (W e))) := by
  refine Measurable.of_eval fun t => Measurable.of_eval fun i => ?_
  let H := fun e => G e ∩ rectangle t i
  have hm : MeasurableSet {z : E × Mark | z.2 ∈ H z.1} :=
    hg.inter (measurable_snd (rectangle_meas _ _))
  have he : (fun e => scans (G e) (N (W e)) t i) =
      fun e => ∫⁻ p, (H e).indicator 1 p ∂N (W e) :=
    funext fun e => (lintegral_indicator_one
      ((measurable_const.prodMk measurable_id') (show MeasurableSet {z : E × Mark | z.2 ∈ H z.1}
        from hm))).symm
  rw [he]
  exact mN hw (F := fun e => (H e).indicator 1) (measurable_one.indicator hm)

def nextPoint (a d : ℝ) (F : Set Mark) (s : ℝ) (ν : State) (w : World) :=
  readPoint (scans (propose a d F s ν) (N w))

lemma nextPoint_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hσ : Measurable σ)
    (hv : Measurable V) (hw : Measurable W) :
    Measurable (fun e => nextPoint a (δ e) F (σ e) (V e) (W e)) :=
  readPoint_meas.comp (scans_of hw (propose_meas a (hδ.comp measurable_fst) hf (hσ.comp measurable_fst)
    (hv.comp measurable_fst) measurable_snd))

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.ask_meas
#print axioms Manuscript.Details.FindMark.propose_meas
#print axioms Manuscript.Details.FindMark.scans_of
#print axioms Manuscript.Details.FindMark.nextPoint_meas

