import StableHeat.Geometric.Ray

/-! Tonelli on the change of variables R = s + h. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

lemma move_time (s a b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioc a b, f h) = ∫⁻ r in Ioc (s+a) (s+b), f (r-s) := by
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_left_eq_self (g := s) (f := (Ioc (s+a) (s+b)).indicator _)]
  exact lintegral_congr fun h => by simp [indicator]

lemma rectangle {τ T : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry f)) :
    (∫⁻ h in Ioc (0:ℝ) 1, ∫⁻ s in Ioc τ T, f s h) ≤
      ∫⁻ r in Ioc τ (T+1), ∫⁻ s in Ioc 0 r, f s (r-s) := by
  let g s r := (Ioc 0 r).indicator (fun s => f s (r-s)) s
  have hg : Measurable (Function.uncurry g) := by
    have he : Function.uncurry g = {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ z.2}.indicator
        (fun z => f z.1 (z.2-z.1)) := by
      ext z
      simp [Function.uncurry,g,indicator]
    rw [he]
    exact (hm.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).indicator
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))
  rw [← lintegral_lintegral_swap (f := f) hm.aemeasurable]
  calc
    _ ≤ (∫⁻ s in Ioc τ T, ∫⁻ r in Ioc τ (T+1), g s r) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      rw [move_time s]
      refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc ?_))
        (lintegral_mono_set (Ioc_subset_Ioc (by simpa using hs.1.le) (by simpa using hs.2)))
      intro r hr
      exact (indicator_of_mem (show s ∈ Ioc 0 r from
        ⟨hτ.trans_lt hs.1,by simpa using hr.1.le⟩) (fun u => f u (r-u))).symm
    _ ≤ _ := by
      rw [lintegral_lintegral_swap hg.aemeasurable]
      apply lintegral_mono
      intro r
      dsimp only
      rw [← lintegral_indicator (s := Ioc 0 r) measurableSet_Ioc]
      exact setLIntegral_le_lintegral _ _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a τ T : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State}
  {S : Type*} [MeasurableSpace S] {s h x : S → ℝ} {o : S → Ω}

lemma mdensity (hu : Predictable ℱ u) (hs : Measurable s) (ho : Measurable o) :
    Measurable (Function.uncurry fun w => u (s w) (o w)) :=
  hu.meas.comp (((hs.comp measurable_fst).prodMk (ho.comp measurable_fst)).prodMk measurable_snd)

lemma maverage (P : Measure Ω) [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Ground a) (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (hx : Measurable x) (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun w => average P E u v (x w) (s w) (h w)) :=
  (mphysical ha E (hh.comp measurable_fst) (hx.comp measurable_fst)
    (mdensity hu (hs.comp measurable_fst) measurable_snd)
    (mdensity hv (hs.comp measurable_fst) measurable_snd)).lintegral_prod_right'

theorem box_bound (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (T : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x : ℝ,
      (∫⁻ h in Ioc (0:ℝ) 1, ∫⁻ s in Ioc τ T, average P E u v x s h) ≤ B := by
  obtain ⟨C,hC,hc⟩ := G_bound E
  let B := ENNReal.ofReal (2*(τ^(-(Lambda a+1/2))*C*mass μ))
  refine ⟨∫⁻ _ in Ioc τ (T+1), B,by
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),fun y => ?_⟩
  apply (rectangle hτ.le (f := average P E u v y)
    (maverage P ha E hx.predictable hy.predictable measurable_const measurable_fst measurable_snd)).trans
  apply setLIntegral_mono' measurableSet_Ioc
  intro r hr
  have hp := hτ.trans hr.1
  refine (ray hx hy ha E hp _).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  apply (le_abs_self _).trans
  apply bound_eval
  intro z
  rw [kernel,shape,abs_mul,abs_of_pos (rpow_pos_of_pos hp _)]
  exact mul_le_mul (rpow_le_rpow_of_nonpos hτ hr.1.le (neg_nonpos.mpr (time_pos ha).le))
    (hc _) (abs_nonneg _) (rpow_nonneg hτ.le _)

end StableHeat.Geometric
