import StableHeat.Selection.Test

/-! A pointwise lower probability estimate for the enlarged cutoff screen. The exceptional set can depend on the entire countable sequence. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}


lemma density_points (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    ∀ᵐ z ∂spacetime, DensityPoint (base a) (Cut.state a d μ) (Cut.density a d μ) z.1 z.2 := by
  let F := fun z : (ℝ × ℝ) × World => Tendsto
    (fun n => M (mesh n) z.1.2 (Cut.state a d μ z.1.1 z.2)) atTop
    (𝓝 (Cut.density a d μ z.1.1 z.2 z.1.2))
  have hm : MeasurableSet {z | F z} :=
    measurableSet_tendsto_fun (fun n => Physical.mM
      (Cut.mstate a d μ measurable_fst.fst measurable_snd) measurable_const measurable_fst.snd)
      (Cut.mdensity _ _ _ measurable_fst.fst measurable_snd measurable_fst.snd)
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · simp only [DensityPoint,ae_iff,ofPred_and]
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
      (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := base a) hm.compl)
        (measurable_const (a := (0:ℝ≥0∞))))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Cut.density_point ha hd μ ht

lemma point_lower (R : Joint.Run a μ e) (hx : R.observed t x)
    (hL : 0 ≤ L) (H η j) :
    let S := Joint.canonicalRun R.ha μ
    ∀ c < (Joint.Q a).real {w | Pass H a L η j x (S.state t w) (S.field t w x)},
      ∀ᶠ n in atTop, c < (base a).real (candidate a (e n) μ (relax H) L η j t x) := by
  intro S c hc
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let U := Joint.Run.build R.ha μ (d := e ∘ φ) (fun _ => R.hd _) (R.vanishes.comp hφ.tendsto_atTop)
  have hp : U.observed t x := ⟨hx.1,fun n => hx.2 (φ n)⟩
  let E := fun n => candidate a (e (φ n)) μ (relax H) L η j t x
  have hu : (Joint.dist a).real (Loeb.ev E) ≤ c :=
    le_of_tendsto' (Loeb.event_real (base a) (A := E) fun _ => mcandidate ..)
      (fun n => not_lt.mp (hbad n))
  have hn : (Joint.Q a).map (fun w => (S.state t w,S.field t w x)) =
      (Joint.dist a).map (U.observe t x) :=
    (S.room_observation hx.1.le x).trans (S.same_observation U hx.1.le x)
  let B₀ := {y : State × ℝ | Pass H a L η j x y.1 y.2}
  have hb : MeasurableSet B₀ := mpass _ _ _ _ _ measurable_const measurable_fst measurable_snd
  have he := congrArg (fun ρ : Measure (State × ℝ) => ρ B₀) hn
  change (Joint.Q a).map (fun w => (S.state t w,S.field t w x)) B₀ = (Joint.dist a).map (U.observe t x) B₀ at he
  rw [Measure.map_apply ((S.solution.adapted t hx.1.le |>.mono
    ((Joint.F a).le _) le_rfl).prodMk (S.solution.predictable.sample _ _)) hb,
    Measure.map_apply (U.observe_meas hx.1.le x) hb] at he
  apply hc.not_ge
  refine le_trans ?_ hu
  refine (congrArg ENNReal.toReal he).trans_le ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [U.observe_cut hp] with w hw h
  exact pass_eventually ((continuous_fst.tendsto _).comp hw)
    ((continuous_snd.tendsto _).comp hw) hL h

end StableHeat.Selection
