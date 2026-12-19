import checks.RegularConvolution
import checks.WeakTerminal

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c e C : ℝ} {B D : ℝ → ℝ → ℝ}

variable [IsProbabilityMeasure P] {N₀ : Poisson.Noise a P ℱ} {Z : Ω → ℝ}
theorem marked_terminal (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    {G : Poisson.Field Ω} {H : SPDE.Density Ω}
    (hH : SPDE.Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ G) (hb : Poisson.Controlled P a T G H)
    (hz : LocalIntegral N₀ 0 T (segmentField G 0 T) Z) :
    Budget P (fun w => |Z w|) ((1+4^a/(a-1))*(inputPower P a T H).toReal^(1/a)) := by
  obtain ⟨I,hI⟩ := controlled_process N₀ ha hT hH hi hf hb
  obtain ⟨hm,he⟩ := hI.mean ha hT hH hi hf hb
  have heq := hz.unique (hI.fixed T ⟨hT,le_rfl⟩).toLocal hT
  have hp : Budget P (peak I T) ((1+4^a/(a-1))*(inputPower P a T H).toReal^(1/a)) :=
    ⟨ae_of_all _ (peak_nonneg I T),hm,he⟩
  apply hp.mono (by have hm : Measurable Z := (hz.adapted hT).mono (ℱ.le T) le_rfl; fun_prop)
    (ae_of_all _ fun _ => abs_nonneg _)
  filter_upwards [heq,hI.cadlag] with w hw hc
  rw [hw]
  have hb' : BddAbove ((fun t => |I t w|) '' Icc 0 T) := by
    obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
      (isCompact_Icc (a := 0) (b := T))).exists_norm_le
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [max_eq_left ht.1,Real.norm_eq_abs] using hC _ ⟨t,ht,rfl⟩
  exact le_csSup hb' ⟨T,⟨hT,le_rfl⟩,rfl⟩



theorem cut_weak (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hu : SPDE.Predictable ℱ u) (hm : Measurable (uncurry B))
    (hi : inputPower P a T (weightedRoot a u B) < ∞)
    (hz : LocalIntegral N₀ 0 T (segmentField (weightedJump a d u B) 0 T) Z) :
    Budget P (fun w => |Z w|) ((1+4^a/(a-1))*(inputPower P a T (weightedRoot a u B)).toReal^(1/a)) :=
  marked_terminal ha hT (weightedRoot_pred a hu hm) hi (weightedJump_known a d hu hm)
    (weightedJump_control a T P u B hd) hz

end Details

end Manuscript

#print axioms Manuscript.Details.marked_terminal
#print axioms Manuscript.Details.cut_weak

