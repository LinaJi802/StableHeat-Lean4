import checks.RegularMassProjection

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

omit [IsProbabilityMeasure P] in
lemma switch_on_set (hu : SPDE.Predictable ℱ u) (P : Measure Ω) [IsFiniteMeasure P] (s t : ℝ) :
    (∫⁻ w, ∫⁻ v in Ioc s t, ∫⁻ y, ENNReal.ofReal (u v w y) ∂volume ∂volume ∂P) =
      ∫⁻ v in Ioc s t, ∫⁻ w, ∫⁻ y, ENNReal.ofReal (u v w y) ∂volume ∂P ∂volume := by
  have hm : Measurable (fun q : (Ω × ℝ) × ℝ => u q.1.2 q.1.1 q.2) :=
    hu.meas.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  exact lintegral_lintegral_swap hm.ennreal_ofReal.lintegral_prod_right'.aemeasurable

lemma field_future_mass (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hs : 0 ≤ s) (t) (he : MeasurableSet[ℱ s] E) :
    (∫⁻ w in E, ∫⁻ v in Ioc s t, ∫⁻ y, ENNReal.ofReal (R.field d μ v w y)
      ∂volume ∂volume ∂P) = ENNReal.ofReal (∫ w in E, wealth R d μ s w ∂P) *
      ENNReal.ofReal (t-s) := by
  have h := R.regular ha hd μ
  rw [switch_on_set (R.field_pred d μ) (P.restrict E) s t]
  have hp := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.represents)
  refine Eq.trans (lintegral_congr_ae (g := fun _ =>
    ENNReal.ofReal (∫ w in E, wealth R d μ s w ∂P)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono_set volume (show Ioc s t ⊆ Ioi 0 from
        fun _ h => hs.trans_lt h.1)) hp] with v hv hw
    rw [← wealth_project R ha hd μ hs hv.1.le he,
      ofReal_integral_eq_lintegral_ofReal (wealth_int R ha hd μ (hs.trans hv.1.le)).integrableOn
        (ae_of_all _ (fun _ => mass_nn _))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw] with w hq
    simp [wealth,mass,FiniteMeasure.ennreal_mass]
    have hr : (R.path d μ v w : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (R.field d μ v w y)) := hq
    rw [hr,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [setLIntegral_const,Real.volume_Ioc]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.switch_on_set
#print axioms Manuscript.Mesh.field_future_mass

