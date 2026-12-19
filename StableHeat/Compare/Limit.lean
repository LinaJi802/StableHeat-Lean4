import StableHeat.Compare.Distinct

/-! The mass gap persists on the common completed probability space. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Selection (finish apart)
variable {e : ℕ → ℝ}

theorem gap_limit (R : Run a μ d) (S : Run a μ e) (hr : 0 < r)
    (he : ∀ n, ε ≤ (base a).real (apart a (d n) (e n) μ r)) :
    ε ≤ (Q a).real {w | mass (R.state finish w) ≠ mass (S.state finish w)} := by
  let A := fun n => apart a (d n) (e n) μ r
  have hm (n) : MeasurableSet (A n) := Selection.mapart ..
  have ht : 0 ≤ finish := by norm_num [finish]
  have hh : MeasurePreserving (back a) (Q a) (dist a) := completion_preserves _
  have hv : ε ≤ (dist a).real (ev A) := ge_of_tendsto' (event_real (base a) hm) he
  rw [← hh.measureReal_preimage (mev hm).nullMeasurableSet] at hv
  have hl := (((R.tracks finish ht).map mass_cont).sub ((S.tracks finish ht).map mass_cont)).abs
  refine hv.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [R.version ht,S.version ht,hh.quasiMeasurePreserving.ae hl] with w hw hw' hL hA
  have hx : r ≤ |mass (R.X finish (back a w)) - mass (S.X finish (back a w))| :=
    ge_of_tendsto hL hA
  simp only [hw,hw',Function.comp_apply]
  exact sub_ne_zero.mp (abs_pos.mp (hr.trans_le hx))

theorem gaps (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hp : StableHeat.p a < 10/9) :
    ∃ (d e : ℕ → ℝ) (R : Run a μ d) (S : Run a μ e),
      0 < (Q a).real {w | mass (R.state finish w) ≠ mass (S.state finish w)} := by
  obtain ⟨r,hr,ξ,hξ,d,hd,hd',he⟩ := Selection.non_cauchy ha hl hμ hp
  exact ⟨d,Mix.grid,Run.build ha μ hd hd',Run.build ha μ Mix.grid_pos Mix.grid_lim,
    hξ.trans_le (gap_limit _ _ hr he)⟩

end StableHeat.Joint
