import checks.StabilityOnChangingStrip

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

/-- The joint strong approximation survives weak perturbation of the initial measure. -/
theorem Run.strong_varying (R : Run a μ D) (h : Tendsto U atTop (𝓝 μ)) (T : ℝ) :
    Strong (base a) (strip T)
      (fun n => panel (Cut.density a (D n) (U n))) (panel R.u) := by
  let X := fun n => panel (Cut.density a (D n) (U n))
  let Y := fun n => panel (Cut.density a (D n) μ)
  let F := fun n w => delta (strip T) (X n w) (Y n w)
  have hi (n) : Integrable (F n) (base a) :=
    (((cut_panel R.ha (R.hd n) (U n) T).int.sub
      (cut_panel R.ha (R.hd n) μ T).int).abs).integral_prod_right
  have hm n : Measurable (uncurry (X n)) := mpanel (Cut.predictable _ _ _)
  have hs := R.strong T
  have hc : Tracks (base a) F (fun _ => 0) := by
    refine track_close (fun n => mdelta (hm n) (hs.meas n)) hi ?_
    simpa only [F,abs_of_nonneg (delta_nn ..)] using spacetime_stability R.ha R.hd h T
  have hx n : ∀ᵐ w ∂base a, Integrable (X n w) (strip T) :=
    (cut_panel R.ha (R.hd n) (U n) T).int.prod_left_ae
  refine ⟨hm,hs.limit_meas,hx,hs.limit_int,?_⟩
  filter_upwards [points hx,hs.fibres,hs.limit_int,hc,hs.tends] with w hw hy hf hh hg
  have ht := hh.add hg
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => delta_nn _ _ _) ?_
  exact (hw.and hy).mono fun _ hn => delta_tri hn.1 hn.2 hf

end StableHeat.Joint

#print axioms StableHeat.Joint.Run.strong_varying

