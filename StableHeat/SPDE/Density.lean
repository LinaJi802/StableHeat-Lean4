import StableHeat.Heat.Density
import StableHeat.Laws.Process

/-! Spatial densities and Gaussian regularization, with a single exceptional
set independent of all subsequent Laplace parameters. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson

def heatTest (h x y : ℝ) := K h (y-x)
def M (h x : ℝ) (μ : State) := eval μ (heatTest h x)
def mesh (n : ℕ) := 1/((n:ℝ)+1)
def spacetime := (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)

lemma mesh_pos (n) : 0 < mesh n := by unfold mesh; positivity
lemma mesh_limit : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n => mesh_pos n⟩

lemma heatTest_data {h : ℝ} (hh : 0 < h) (x) : Data (heatTest h x) :=
  ⟨K_bb hh x,fun _ => (K_pos hh _).le⟩

lemma M_nn {h : ℝ} (hh : 0 < h) (x μ) : 0 ≤ M h x μ := eval_nn μ (heatTest_data hh _).nn

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a : ℝ} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {u : Density Ω}

lemma pred_le (ℱ : Filtration ℝ m) : pred ℱ ≤ inferInstanceAs (MeasurableSpace (ℝ × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,A,hA,rfl⟩
  exact measurableSet_Ioi.prod (ℱ.le _ _ hA)

lemma Predictable.meas (h : Predictable ℱ u) :
    Measurable (fun z : (ℝ × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
  h.mono (MeasurableSpace.prod_mono (pred_le ℱ) le_rfl) le_rfl

lemma Predictable.sample (h : Predictable ℱ u) (s y) : Measurable fun ω => u s ω y :=
  h.meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

lemma density_int {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (he : (μ : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (f y)) :
    Integrable f := by
  have hi : Integrable (fun _ => (1:ℝ)) (μ : Measure ℝ) := integrable_const _
  rw [he,integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [one_mul,ENNReal.toReal_ofReal (hn _)] using hi

lemma M_density {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (he : (μ : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (f y))
    {h : ℝ} (hh : 0 < h) (x) : M h x μ = Heat.P h f x := by
  rw [P_density hm hh,M,eval,he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,heatTest,mul_comm]

lemma Solution.density_fubini (h : Solution N μ X u) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂spacetime, Tendsto (fun n => Heat.P (mesh n) (u z.1 ω) z.2) atTop
      (𝓝 (u z.1 ω z.2)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.represents] with ω hw
  have hm : Measurable (Function.uncurry (fun s y => u s ω y)) :=
    h.predictable.meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hw] with s hs
    have hi := density_int (h.predictable.space s ω) (h.nonneg s ω) hs
    exact (ae_P_limit hi (h.predictable.space s ω)).mono fun _ hx => hx.comp mesh_limit
  · apply measurableSet_tendsto_fun _ hm
    intro n
    exact param_P measurable_const measurable_snd (hm.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

def DensityPoint (P : Measure Ω) (X : Path Ω) (u : Density Ω) (s y : ℝ) :=
  0 < s ∧ ∀ᵐ ω ∂P, Tendsto (fun n => M (mesh n) y (X s ω)) atTop (𝓝 (u s ω y))

theorem Solution.density_point [IsProbabilityMeasure P] (h : Solution N μ X u) :
    ∀ᵐ z ∂spacetime, DensityPoint P X u z.1 z.2 := by
  let Q := volume.restrict (Ioi (0:ℝ))
  let p := fun ω (z : ℝ × ℝ) =>
    Tendsto (fun n => Heat.P (mesh n) (u z.1 ω) z.2) atTop (𝓝 (u z.1 ω z.2))
  have hp : MeasurableSet {w : Ω × ℝ × ℝ | p w.1 w.2} := by
    apply measurableSet_tendsto_fun _ (h.predictable.meas.comp
      (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
    intro n
    exact param_P measurable_const (measurable_snd.comp measurable_snd)
      (h.predictable.meas.comp
        (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have hi : ∀ᵐ z ∂Q.prod (volume : Measure ℝ), ∀ᵐ ω ∂P, p ω z :=
    (Measure.ae_ae_comm hp).mp h.density_fubini
  have hr := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.represents)
  filter_upwards [hi,Measure.quasiMeasurePreserving_fst.ae hr,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume)
      (measurableSet_Ioi (a := (0:ℝ))))] with z hz he hs
  refine ⟨hs,?_⟩
  filter_upwards [hz,he] with ω hw hw'
  apply hw.congr'
  exact .of_forall fun n => (M_density (h.predictable.space z.1 ω) (h.nonneg z.1 ω) hw'
    (mesh_pos n) z.2).symm

end StableHeat.SPDE
