import StableHeat.Geometric.Rectangle

/-! The geometric integral for any finite spatial weight measure. -/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

namespace SPDE
abbrev Site (Ω : Type*) := ℝ × ℝ × Ω
def zone {Ω : Type*} [MeasurableSpace Ω] (θ : Measure ℝ) (P : Measure Ω) (τ T : ℝ) :=
  θ.prod ((volume.restrict (Ioc τ T)).prod P)
instance {Ω : Type*} [MeasurableSpace Ω] (θ : Measure ℝ) [IsFiniteMeasure θ]
    (P : Measure Ω) [IsFiniteMeasure P] (τ T : ℝ) : IsFiniteMeasure (zone θ P τ T) := by
  unfold zone; infer_instance
def localDensity {Ω : Type*} (u : Density Ω) (w : Site Ω) := u w.2.1 w.2.2
end SPDE

namespace Geometric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a τ T : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State}

def profile (a h : ℝ) (u : Density Ω) (w : Site Ω) :=
  rescale a h w.1 (localDensity u w)
def integrand (E : Ground a) (u v : Density Ω) (h : ℝ) (w : Site Ω) :=
  H E (profile a h u w) (profile a h v w)
def I (θ : Measure ℝ) (P : Measure Ω) (τ T : ℝ) (E : Ground a)
    (u v : Density Ω) (h : ℝ) :=
  ENNReal.ofReal (h^(-ρ a (Lambda a))) * ∫⁻ w, integrand E u v h w ∂zone θ P τ T

lemma mprofile {S : Type*} [MeasurableSpace S] {k : S → ℝ} {w : S → Site Ω} (a)
    (hu : Predictable ℱ u) (hk : Measurable k) (hw : Measurable w) :
    Measurable (Function.uncurry fun z => profile a (k z) u (w z)) :=
  mrescale a hk hw.fst (mdensity hu hw.snd.fst hw.snd.snd)

lemma mintegrand (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (Function.uncurry (integrand E u v)) :=
  mH ha E (mprofile a hu measurable_fst measurable_snd)
    (mprofile a hv measurable_fst measurable_snd)

lemma mI (θ : Measure ℝ) [IsFiniteMeasure θ] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ T) (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (I θ P τ T E u v) :=
  ((measurable_id'.pow_const (-ρ a (Lambda a))).ennreal_ofReal).mul
    ((mintegrand ha E hu hv).lintegral_prod_right (ν := zone θ P τ T))

lemma I_eq (θ : Measure ℝ) [IsFiniteMeasure θ] (τ T)
    (hx : Solution N μ X u) (hy : Solution N μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Ground a) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal h⁻¹ * I θ P τ T E u v h =
      ∫⁻ x, ∫⁻ s in Ioc τ T, average P E u v x s h ∂volume ∂θ := by
  have hm : Measurable (integrand E u v h) := by
    have ht : Measurable (fun _ : Site Ω => h) := measurable_const
    exact mH ha E (mprofile a hx.predictable ht measurable_id')
      (mprofile a hy.predictable ht measurable_id')
  rw [I,zone,lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hk : Measurable (fun z => integrand E u v h (x,z)) := hm.comp (show Measurable (fun z : ℝ × Ω => (x,z)) by fun_prop)
  rw [lintegral_prod _ hk.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => (change_variables ha hh E (hx.predictable.space s ω)
    (hy.predictable.space s ω) (hx.nonneg s ω) (hy.nonneg s ω) x).symm

theorem logarithmic (θ : Measure ℝ) [IsFiniteMeasure θ] (hx : Solution N μ X u)
    (hy : Solution N μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (T) :
    (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * I θ P τ T E u v h) < ⊤ := by
  obtain ⟨B,hB,hb⟩ := box_bound hx hy ha E hτ T
  let R h x := ∫⁻ s in Ioc τ T, average P E u v x s h
  have hm : Measurable (Function.uncurry R) :=
    (maverage P ha E hx.predictable hy.predictable (measurable_snd.comp measurable_fst)
      measurable_snd (measurable_fst.comp measurable_fst)).lintegral_prod_right'
  have he : (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * I θ P τ T E u v h) =
      (∫⁻ h in Ioc (0:ℝ) 1, ∫⁻ x, R h x ∂θ) :=
    setLIntegral_congr_fun measurableSet_Ioc fun _ hh => I_eq _ _ _ hx hy ha E hh.1
  rw [he,lintegral_lintegral_swap hm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => B) hb) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hB (measure_lt_top _ _)

end Geometric
end StableHeat
