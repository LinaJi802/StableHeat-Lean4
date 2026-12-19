import checks.VarianceAccount
import checks.RiseExpansion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]
open Growth.SourceStop

lemma held_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (ht : t ≤ 1) (hv : 0 ≤ v) (he : MeasurableSet[ℱ v] E) :
    (∫ w in E, I t w ∂P) = ∫ w in E, I (min v t) w ∂P := by
  rcases le_total v t with h|h
  · rw [min_eq_left h]
    exact bare_project ha hd hi hv h (ht.trans (by norm_num)) he
  rw [min_eq_right h]

lemma rise_lp (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hv : 0 ≤ v) :
    MemLp (rise I s t v) 2 P :=
  (bare_lp ha hd hi (le_min hv (hs.trans hst)) ((min_le_right ..).trans ht)).sub
    (bare_lp ha hd hi (le_min hv hs) ((min_le_right ..).trans (hst.trans ht)))

lemma rise_endpoint (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Endpoint P ℱ (rise I s t) := by
  have hf (v) (hv : 0 ≤ v) (hv' : v ≤ 1) := (bare_lp ha hd hi hv hv').integrable (by norm_num)
  have hi' (v) (hv : 0 ≤ v) := (rise_lp ha hd hi hs hst ht hv).integrable (by norm_num)
  refine ⟨hi' _ zero_le_one,?_,rise_right hi⟩
  intro v hv
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le v) (hi' _ zero_le_one)
    (fun _ _ _ => (hi' _ hv.1).integrableOn) _
    (rise_measurable hi hs hst ht hv.1).aestronglyMeasurable
  intro E he _
  simp only [rise,min_eq_right ht,min_eq_right (hst.trans ht)]
  rw [integral_sub (hf _ (hs.trans hst) ht).integrableOn (hf _ hs (hst.trans ht)).integrableOn,
    integral_sub (hf _ (le_min hv.1 (hs.trans hst)) ((min_le_left ..).trans hv.2)).integrableOn
      (hf _ (le_min hv.1 hs) ((min_le_left ..).trans hv.2)).integrableOn,
    held_mean ha hd hi ht hv.1 he,
    held_mean ha hd hi (hst.trans ht) hv.1 he]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.held_mean
#print axioms Manuscript.Mesh.rise_lp
#print axioms Manuscript.Mesh.rise_endpoint

