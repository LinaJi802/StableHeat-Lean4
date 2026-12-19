import checks.PathFromScans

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
variable {n k i j : ℕ} {E : Type*} [MeasurableSpace E] {V : E → State}
  {W : E → World} {L : E → ℝ × State} {σ δ : E → ℝ}

lemma cursor_variable (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    {i : E → ℕ} (hi : Measurable i) : Measurable (fun e => cursor a (δ e) F (V e) (W e) (i e)) := by
  have hh : Measurable (fun z : E × ℕ => cursor a (δ z.1) F (V z.1) (W z.1) z.2) :=
    measurable_from_prod_countable_left (cursor_meas a hδ hf hv hw)
  exact hh.comp (measurable_id'.prodMk hi)

lemma scanState_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) : Measurable (fun e => scanState a (δ e) F (V e) (W e) (σ e)) := by
  have hi := lookup_meas a hδ hf hv hw ht
  have hc := cursor_variable a hδ hf hv hw hi
  have he := nextPoint_meas a hδ hf hc.fst hc.snd hw
  refine Measurable.ite (measurableSet_lt measurable_const ht) ?_ hv
  exact Measurable.ite (measurableSet_eq_fun he.fst ht)
    (cursor_variable a hδ hf hv hw (hi.add_const 1)).snd
    (mtrimState.comp (first_meas a hδ (ht.sub hc.fst) hc.snd))

lemma scanDensity_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) {Y : E → ℝ} (hy : Measurable Y) :
    Measurable (fun e => scanDensity a (δ e) F (V e) (W e) (σ e) (Y e)) := by
  have hc := cursor_variable a hδ hf hv hw (lookup_meas a hδ hf hv hw ht)
  have hh := ht.sub hc.fst
  have hs : Measurable (fun e => survival a (δ e) (σ e -
      (cursor a (δ e) F (V e) (W e) (lookup a (δ e) F (V e) (W e) (σ e))).1)) :=
    by unfold survival kill; fun_prop
  exact (Measurable.ite (measurableSet_lt measurable_const hh)
    (hs.mul (Physical.mM hc.snd hh hy).ennreal_ofReal)
    (measurable_const (a := (0:ℝ≥0∞)))).ennreal_toReal

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.cursor_variable
#print axioms Manuscript.Details.FindMark.scanState_meas
#print axioms Manuscript.Details.FindMark.scanDensity_meas

