import StableHeat.Transfer.Event

/-! A finite-grid event with slack persists under joint convergence, including after the change of law. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


open Loeb
variable {E : ℕ → Set World} {u v : ℕ → State} {D w : ℕ → ℝ}

def checkpoints (a d : ℝ) (μ ν : State) (j : ℕ) (b z : ℝ) :=
  {ω | AtGrid (excess a d μ ν) j b z ω}

lemma checkpoint_meas (a d μ ν j b z) : MeasurableSet (checkpoints a d μ ν j b z) := by
  simp only [checkpoints,AtGrid,ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (mexcess _ _ _ _ _)

lemma hit_limit (R : Joint.Run a μ D) (S : Joint.Run a ν D)
    (hu : Tendsto u atTop (𝓝 μ)) (hv : Tendsto v atTop (𝓝 ν))
    (j : ℕ) (b) (hz : 0 < z) :
    ∀ᵐ y ∂Joint.Q a, AtGrid (capital R.state S.state) j b z y →
      Joint.back a y ∈ ev (fun n => checkpoints a (D n) (u n) (v n) j b (z/2)) := by
  have hh : ∀ᵐ y ∂Joint.Q a, ∀ i ≤ j, Tendsto (fun n =>
      excess a (D n) (u n) (v n) (epoch j i) ((Joint.back a y).get n)) Loeb.L
      (𝓝 (capital R.state S.state (epoch j i) y)) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    have ht := (epoch_mem hi).1
    have h := (R.varying hu ht).sub (S.varying hv ht)
    filter_upwards [R.version ht,S.version ht,
      (Poisson.completion_preserves (Joint.dist a)).quasiMeasurePreserving.ae h] with y hr hs hy
    rw [capital,hr,hs]
    exact hy
  filter_upwards [hh] with y hy h
  refine (eventually_all_finite (finite_Iic j)).mpr fun i hi => ?_
  have h' := lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self hz)
    (rpow_pos_of_pos (grid_pos i) b)) (h i hi)
  exact (hy i hi).eventually (le_mem_nhds h')

lemma grid_transfer (R : Joint.Run a μ D) (S : Joint.Run a ν D)
    (hu : Tendsto u atTop (𝓝 μ)) (hv : Tendsto v atTop (𝓝 ν)) (hw : Tendsto w atTop (𝓝 m))
    (hc : ∀ n, Couple a (D n) (u n) (v n) (w n))
    (H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field) (q : Share H m)
    (hz : 0 < z) (hg : Likely (shifted (Joint.Q a) R.state S.state m) (3/50)
      (AtGrid (capital R.state S.state) j b z)) :
    ∃ n, Likely (biased a (D n) (u n) (v n) (w n)) (3/20)
      (AtGrid (excess a (D n) (u n) (v n)) j b (z/2)) := by
  by_contra! hn
  let E (n) := checkpoints a (D n) (u n) (v n) j b (z/2)
  have he (n) : MeasurableSet (E n) := checkpoint_meas ..
  have hb (n) : (biased a (D n) (u n) (v n) (w n)).real (E n) ≤ 1-3/20 := by
    let _ := (hc n).prob
    exact le_of_not_gt fun h => hn n (Likely.of_lower (he n) h.le)
  have hh := event_bound R S hu hv hw q.positive hc he hb
  let _ := q.prob
  have hl := (hg.lift (p₂ := fun y => Joint.back a y ∈ ev E)
    (Share.ae (hit_limit R S hu hv j b hz))).lower
  change 1-(3:ℝ)/50 ≤ (shifted (Joint.Q a) R.state S.state m).real (Joint.back a ⁻¹' ev E) at hl
  rw [limit_weight R S H q (mev he)] at hl
  exact (by norm_num : ¬(1-(3:ℝ)/50 ≤ 1-3/20)) (hl.trans hh.le)

end StableHeat.Cut
