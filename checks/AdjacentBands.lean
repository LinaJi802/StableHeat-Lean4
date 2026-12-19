import StableHeat.Bands.Windows

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def adjacentBand (R : Ω → ℝ) (b : ℝ) := {w | R w ∈ Ioc (b/4) b}

omit m in
lemma adjacent_eq (R : Ω → ℝ) (b : ℝ) :
    adjacentBand R b = band R b ∪ band R (b/2) := by
  ext w
  simp only [adjacentBand,band,mem_union,mem_ofPred_eq,mem_Ioc]
  constructor
  · rintro ⟨hl,hu⟩
    rcases le_or_gt (R w) (b/2) with h|h
    · exact .inr ⟨by linarith,h⟩
    · exact .inl ⟨h,hu⟩
  rintro (⟨hl,hu⟩|⟨hl,hu⟩) <;> constructor <;> linarith

lemma adjacent_prob (hr : Measurable R) (b : ℝ) :
    P.real (adjacentBand R b) = P.real (band R b) + P.real (band R (b/2)) := by
  rw [adjacent_eq]
  have hd : Disjoint (band R b) (band R (b/2)) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.2) hx.1
  exact measureReal_union hd (band_meas hr _) (measure_ne_top _ _) (measure_ne_top _ _)

lemma adjacent_cover (hu : ∀ w, 0 ≤ U w) (hv : ∀ w, 0 ≤ V w)
    (P : Measure Ω) [IsProbabilityMeasure P] (b : ℝ) :
    P.real (band (U+V) b) ≤ P.real (adjacentBand U b) + P.real (adjacentBand V b) := by
  rw [adjacent_eq,adjacent_eq]
  exact (measureReal_mono (cover hu hv b)).trans (measureReal_union_le _ _)

def halfLogs (s b d : ℝ) := (1+log (s/b))^d + (1+log (2*s/b))^d

lemma halfLogs_le (hd : 0 ≤ d) (hb : b ∈ Ioc 0 s) :
    halfLogs s b d ≤ (1+logCost d)*(1+log (s/b))^d := by
  have hp := hb.1
  have hs := hp.trans_le hb.2
  have hl := log_nonneg ((one_le_div hp).mpr hb.2)
  have hh := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  rw [halfLogs,add_mul,one_mul,show 2*s/b = 2*(s/b) by ring,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
  refine add_le_add le_rfl ?_
  rw [logCost,← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (by positivity) (by nlinarith only [mul_nonneg hh hl]) hd

end Details

end Manuscript

#print axioms Manuscript.Details.adjacent_eq
#print axioms Manuscript.Details.adjacent_prob
#print axioms Manuscript.Details.adjacent_cover
#print axioms Manuscript.Details.halfLogs_le

