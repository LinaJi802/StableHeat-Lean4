import checks.MovingIncome

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

def densityPay (ε T h : ℝ) (u v : Density Ω) (p : (ℝ × ℝ) × Ω) :=
  ratio T (p.1.2+h) p.1.1 *
    q.φ (D h p.1.1 (u p.1.2 p.2) (v p.1.2 p.2)) (A h p.1.1 (u p.1.2 p.2) (v p.1.2 p.2)+ε)

lemma mdensityPay (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ε T h) :
    Measurable (densityPay q ε T h u v) := by
  have hm (f : Density Ω) (hf : Predictable ℱ f) :
      Measurable (fun p : (ℝ × ℝ) × Ω => av h p.1.1 (f p.1.2 p.2)) :=
    mav (Geometric.mdensity hf (measurable_snd.comp measurable_fst) measurable_snd)
      (measurable_fst.comp measurable_fst) measurable_const
  have hf := hm u hu
  have hg := hm v hv
  exact (mratio T ((measurable_snd.comp measurable_fst).add_const h)
    (measurable_fst.comp measurable_fst)).mul
    (q.mφ (hf.sub hg) ((hf.add hg).add_const ε))

abbrev stripMeasure (s t : ℝ) :=
  spatialWeight.prod (volume.restrict (Ioc s t))

lemma pay_joint (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s) (t ε h T) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => weightedPay q ε T P X Y p.2 h p.1)
      (stripMeasure s t) := by
  have hm : Measurable (fun p => ∫ ω, densityPay q ε T h u v (p,ω) ∂P) :=
    (mdensityPay q hx.predictable hy.predictable ε T h).stronglyMeasurable.integral_prod_right'.measurable
  have hu := Measure.ae_ae_of_ae_prod (time_slices hx hs t)
  have hv := Measure.ae_ae_of_ae_prod (time_slices hy hs t)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hu.and hv)] with p hp
  rw [weightedPay,pay,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp.1,hp.2] with w hf hg
  change Represents (X p.2 w) (u p.2 w) at hf
  change Represents (Y p.2 w) (v p.2 w) at hg
  simp only [densityPay,offset_eq,amount,heat,M,hf.eval,hg.eval,A,D,av]

end StableHeat.Physical

#print axioms StableHeat.Physical.mdensityPay
#print axioms StableHeat.Physical.pay_joint

