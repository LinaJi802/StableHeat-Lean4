import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import StableHeat.Strong.UI

/-! The space-time densities as genuine Borel random variables in L¹. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {u : Density Ω}
  {U : Ω → ℝ × ℝ → ℝ}


abbrev Lone (T : ℝ) := Lp ℝ 1 (strip T)
scoped instance lmeas (T) : MeasurableSpace (Lone T) := borel _
scoped instance lborel (T) : BorelSpace (Lone T) := ⟨rfl⟩

open scoped Classical

def pack (T : ℝ) (u : ℝ × ℝ → ℝ) : Lone T :=
  if h : Integrable u (strip T) then h.toL1 u else 0

lemma pack_coe {u : ℝ × ℝ → ℝ} (h : Integrable u (strip T)) :
    ⇑(pack T u) =ᵐ[strip T] u := by
  rw [pack,dite_eq_left h]; exact h.coeFn_toL1

lemma distance_formula (x y : Lone T) :
    Dist.dist x y = Loeb.delta (strip T) x y := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub x y).mono fun z hz => by
    simp only [hz,Pi.sub_apply,norm_eq_abs])

lemma pack_dist {u v : ℝ × ℝ → ℝ} (hu : Integrable u (strip T)) (hv : Integrable v (strip T)) :
    Dist.dist (pack T u) (pack T v) = Loeb.delta (strip T) u v := by
  rw [distance_formula]
  exact integral_congr_ae (((pack_coe hu).and (pack_coe hv)).mono fun _ h => by simp only [h.1,h.2])

lemma integrable_set (T : ℝ) (hm : Measurable (uncurry U)) :
    MeasurableSet {w | Integrable (U w) (strip T)} := by
  have he : {w | Integrable (U w) (strip T)} =
      {w | (∫⁻ z, ‖U w z‖ₑ ∂strip T) < ∞} := by
    ext w
    have hh : Measurable (U w) := hm.comp (measurable_const.prodMk measurable_id')
    exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2,
      fun h => ⟨hh.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
  rw [he]
  exact measurableSet_lt hm.eNorm.lintegral_prod_right' measurable_const

lemma dist_meas (hm : Measurable (uncurry U)) (v : Lone T) :
    Measurable (fun w => Dist.dist (pack T (U w)) v) := by
  have he : (fun w => Dist.dist (pack T (U w)) v) = fun w =>
      if Integrable (U w) (strip T) then Loeb.delta (strip T) (U w) v else Dist.dist 0 v := by
    ext w
    split
    next h =>
      rw [distance_formula]
      exact integral_congr_ae ((pack_coe h).mono fun _ hh => by simp only [hh])
    next h => rw [pack,dite_eq_right h]
  rw [he]
  have hv : Measurable (uncurry fun _ : Ω => ⇑v) := (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  exact Measurable.ite (integrable_set T hm) (mdelta hm hv) measurable_const

lemma via_dist {E : Type*} [MetricSpace E] [SecondCountableTopology E] [mE : MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} (h : ∀ x, Measurable fun w => Dist.dist (X w) x) : Measurable X := by
  let D := {U : Set E | ∃ x r, Metric.ball x r = U}
  have hb : TopologicalSpace.IsTopologicalBasis D := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x,r,rfl⟩; exact Metric.isOpen_ball
    intro x s hx hs
    obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨_,⟨x,r,rfl⟩,Metric.mem_ball_self hr,hh⟩
  rw [show mE = MeasurableSpace.generateFrom D from
    (‹BorelSpace E›.measurable_eq).trans hb.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨x,r,rfl⟩
  exact measurableSet_lt (h x) measurable_const

lemma pack_meas (T) (hm : Measurable (uncurry U)) : Measurable (fun w => pack T (U w)) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact via_dist (dist_meas hm)

end StableHeat.Joint

