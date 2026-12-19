import StableHeat.Forecast.Rep
import StableHeat.Strong.Block

/-! Integrating the spatial approximation error over a finite time horizon. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}
  {u v : Density Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma mpanel (h : Predictable ℱ u) : Measurable (uncurry (panel u)) :=
  h.meas.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)

lemma layer {G : (ℝ × ℝ) × Ω → ℝ} {b : ℝ → ℝ}
    (hm : Measurable G) (hn : ∀ z, 0 ≤ G z) (hb : Budget (spanTime T) b C)
    (he : ∀ t > 0, Budget (volume.prod P) (fun q => G ((t,q.1),q.2)) (b t)) :
    Budget ((strip T).prod P) G C := by
  apply Budget.of_cap hm (ae_of_all _ hn) hb.pos
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  unfold strip
  rw [lintegral_prod _ hm.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
  refine (lintegral_mono_ae ?_).trans hb.cap
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := (he t ht.1).cap
  have hx : Measurable (fun q : ℝ × Ω => G ((t,q.1),q.2)) :=
    hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod _ hx.ennreal_ofReal.aemeasurable] at h
  exact h

lemma panel_budget (T) (hu : Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (he : ∀ t > 0, Budget (volume.prod P) (fun z => u t z.2 z.1) (mass μ)) :
    Budget ((strip T).prod P) (fun q => panel u q.2 q.1)
      ((spanTime T).real univ * mass μ) :=
  layer ((mpanel hu).comp measurable_swap) (fun _ => hn _ _ _)
    (Budget.constant _ (mass_nn μ)) he

lemma cut_slice {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    Budget (volume.prod (base a)) (fun z => Cut.density a d μ t z.2 z.1) (mass μ) :=
  Budget.prod (slice_meas (Cut.predictable _ _ _) t)
    (ae_of_all _ fun _ => Cut.density_nn _ _ _ _ _ _) (M_budget μ ht)
    (ae_of_all _ fun x => Cut.density_budget ha hd μ ht x)

lemma cut_panel {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) :
    Budget ((strip T).prod (base a)) (fun q => panel (Cut.density a d μ) q.2 q.1)
      ((spanTime T).real univ * mass μ) :=
  panel_budget T (Cut.predictable _ _ _) (Cut.density_nn _ _ _) (fun _ => cut_slice ha hd μ)

lemma Run.u_panel (R : Run a μ d) (T) :
    Budget ((strip T).prod (dist a)) (fun q => panel R.u q.2 q.1)
      ((spanTime T).real univ * mass μ) :=
  panel_budget T R.pred_u R.u_nn (fun _ => R.u_slice)

end StableHeat.Joint

