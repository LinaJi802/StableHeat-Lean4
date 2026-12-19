import checks.RegularMassIntegral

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

def maxMass (X : SPDE.Path Ω) (T : ℝ) (w : Ω) :=
  sSup ((fun t => mass (X t w)) '' Icc 0 T)

omit m in
lemma maxMass_to_peak {w : Ω} (hc : IsCadlag (fun t => X (max t 0) w))
    (hT : 0 ≤ T) (hv : 2 * mass μ < v) (h : v < maxMass X T w) :
    v/2 < peak (fun t w => mass (X t w) - mass μ) T w := by
  let I := fun t => mass (X t w) - mass μ
  have hI : IsCadlag (fun t => I (max t 0)) :=
    (hc.continuous_comp mass_cont).sub (IsCadlag.const (c := mass μ))
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hI
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  have hb : BddAbove ((fun t => |I t|) '' Icc 0 T) := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [max_eq_left ht.1,Real.norm_eq_abs] using hC _ ⟨t,ht,rfl⟩
  by_contra! hn
  apply h.not_ge
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  have ht' := (le_abs_self (I t)).trans ((le_csSup hb ⟨t,ht,rfl⟩).trans hn)
  dsimp only [I] at ht'
  linarith

lemma mass_to_peak [IsProbabilityMeasure P]
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => X (max t 0) w))
    (hT : 0 ≤ T) (hv : 2 * mass μ < v) :
    P.real {w | v < maxMass X T w} ≤
      P.real {w | v/2 < peak (fun t w => mass (X t w) - mass μ) T w} :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (hc.mono fun _ hw => maxMass_to_peak hw hT hv))

end Details

end Manuscript

#print axioms Manuscript.Details.maxMass_to_peak
#print axioms Manuscript.Details.mass_to_peak

