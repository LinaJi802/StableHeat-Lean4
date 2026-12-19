import StableHeat.Fund.Exit

/-! Selecting a deterministic parameter by integrating the loss in parameter space. -/
noncomputable section
namespace StableHeat.Budget
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ ν : Measure U} {σ : Measure V} {f : U → ℝ} {F : U × V → ℝ} {C D : ℝ}

lemma smaller (h : Budget μ f C) (hk : ν ≤ μ) : Budget ν f C :=
  ⟨ae_mono hk h.nn,h.int.mono_measure hk,(integral_mono_measure hk h.nn h.int).trans h.le⟩

lemma mul_right (h : Budget μ f C) (hd : 0 ≤ D) :
    Budget μ (fun x => f x*D) (C*D) := by
  rw [mul_comm C]; exact (h.scale hd).transfer (ae_of_all _ fun _ => mul_comm _ _)

lemma full [SFinite σ] (hm : Measurable F)
    (h : Budget μ f C) (hb : ∀ᵐ u ∂μ, Budget σ (fun v => F (u,v)) (f u)) :
    Budget (μ.prod σ) F C :=
  prod hm ((Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr
    (hb.mono fun _ hu => hu.nn)) h hb

lemma project [SFinite μ] [SFinite σ] (h : Budget (μ.prod σ) F C) :
    Budget σ (fun v => ∫ u, F (u,v) ∂μ) C := by
  have hs := h.int.swap
  refine ⟨?_,h.int.integral_prod_right,(integral_prod_symm F h.int).symm.trans_le h.le⟩
  have hn := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.nn
  exact (Measure.ae_ae_of_ae_prod hn).mono fun _ hv => integral_nonneg_of_ae hv

lemma choose [SFinite μ] [IsFiniteMeasure σ] {p : V → Prop} (h : Budget (μ.prod σ) F C)
    (hp : ∀ᵐ v ∂σ, p v) (hd : C < σ.real univ * D) :
    ∃ v, p v ∧ Budget μ (fun u => F (u,v)) D := by
  by_contra! hn
  have hh := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.nn
  have he : (fun _ => D) ≤ᵐ[σ] (fun v => ∫ u, F (u,v) ∂μ) := by
    filter_upwards [hp,h.int.prod_left_ae,Measure.ae_ae_of_ae_prod hh] with v hv hi hv'
    exact le_of_not_ge fun hl => hn v hv ⟨hv',hi,hl⟩
  have hk := (integral_mono_ae (integrable_const _) h.project.int he).trans h.project.le
  rw [integral_const,smul_eq_mul] at hk
  exact hd.not_ge hk

end StableHeat.Budget
