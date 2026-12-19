import checks.UnweightedVariance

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

lemma bare_mark_square (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hs : 0 ≤ s) (t) (w : Ω) :
    (∫⁻ p, ENNReal.ofReal (segmentField (bare R d μ) s t w p ^ 2)
      ∂StableHeat.intensity a) = ENNReal.ofReal (Cut.err a d) *
      ∫⁻ v in Ioc s t, ∫⁻ y, ENNReal.ofReal (R.field d μ v w y) := by
  have hm := bare_known R d μ
  have hp : Measurable (fun p => ENNReal.ofReal (segmentField (bare R d μ) s t w p ^ 2)) :=
    ((hm.segment _ _).meas.of_uncurry_left.pow_const 2).ennreal_ofReal
  rw [StableHeat.intensity,lintegral_prod _ hp.aemeasurable,
    ← Measure.restrict_restrict_of_subset (show Ioc s t ⊆ Ioi 0 from fun _ h => hs.trans_lt h.1),
    ← lintegral_indicator measurableSet_Ioc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have hv : Measurable (fun q => ENNReal.ofReal (segmentField (bare R d μ) s t w (v,q) ^ 2)) :=
    hp.comp (measurable_prodMk_left (x := v))
  rw [lintegral_prod _ hv.aemeasurable]
  by_cases he : v ∈ Ioc s t
  · rw [indicator_of_mem he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    simp only [segmentField,ite_eq_left he]
    change markSquare a (bare R d μ) w (v,y) = _
    have hn : 0 ≤ Joint.panel (R.field d μ) w (v,y) := (R.regular ha hd μ).nonneg _ _ _
    rw [bare,missing_exact ha hd _ _ hn,one_pow,one_mul,mul_comm,
      ENNReal.ofReal_mul (Cut.err_pos ha hd).le]
    rfl
  rw [indicator_of_notMem he]
  simp [segmentField,he]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_mark_square

