import StableHeat.Forecast.Clock

/-! The density is recovered from a sequence of strictly predictable heat forecasts. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}


def sample (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j : ℕ) (X : Path Ω) (t : ℝ) (w : Ω) :=
  if 0 < t then X (Clock.past ha μ j t) w else 0

def forecast (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j : ℕ) (X : Path Ω) : Density Ω :=
  fun t w x => M (t-Clock.past ha μ j t) x (sample ha μ j X t w)

omit m in
lemma forecast_eq (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j : ℕ) (X : Path Ω) (ht : 0 < t) (w x) :
    forecast ha μ j X t w x = M (t-Clock.past ha μ j t) x (X (Clock.past ha μ j t) w) := by
  rw [forecast,sample,ite_eq_left ht]

omit m in
lemma forecast_nn (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j : ℕ) (X : Path Ω) (t w x) :
    0 ≤ forecast ha μ j X t w x := by
  by_cases ht : 0 < t
  · rw [forecast_eq _ _ _ _ ht]
    exact M_nn (sub_pos.mpr (scheduled _ _ _ ht).1) _ _
  · simp [forecast,sample,ht,M]

lemma sample_meas (ha : a ∈ Ioo (1:ℝ) 2) (μ j)
    (hx : ∀ t ≥ 0, Measurable[ℱ t] (X t)) :
    Measurable[pred ℱ] (fun p : ℝ × Ω => sample ha μ j X p.1 p.2) := by
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  intro B hB
  let D := fun i => Ioi (moment i) ×ˢ (X (moment i) ⁻¹' B)
  have md (i) : MeasurableSet (D i) :=
    MeasurableSpace.measurableSet_generateFrom ⟨_,_,hx _ (moment_nn i) hB,rfl⟩
  let I := fun p : ℝ × Ω => index ha μ j p.1
  have mi : Measurable I := (mindex _ _ _).comp (Cut.pred_time ℱ)
  have hu : MeasurableSet {p | p ∈ D (I p)} := by
    have he : {p | p ∈ D (I p)} = ⋃ i, (I ⁻¹' {i}) ∩ D i := by
      ext; simp
    rw [he]
    exact MeasurableSet.iUnion fun i => (mi (measurableSet_singleton i)).inter (md i)
  have he : (fun p : ℝ × Ω => sample ha μ j X p.1 p.2) ⁻¹' B =
      {p | p ∈ D (I p)} ∪ ((Prod.fst ⁻¹' Iic (0:ℝ)) ∩ {p | (0:State) ∈ B}) := by
    ext p
    by_cases ht : 0 < p.1
    · have hh : moment (I p) < p.1 := (scheduled ha μ j ht).1
      simp [D,hh,sample,ht,Clock.past,I,ht.not_ge]
    · have hh := (not_lt.mpr ((not_lt.mp ht).trans (moment_nn (I p))))
      simp [D,hh,sample,ht,not_lt.mp ht]
  rw [he]
  exact hu.union (((Cut.pred_time ℱ) measurableSet_Iic).inter (measurable_const (a := (0:State)) hB))

lemma forecast_pred (ha : a ∈ Ioo (1:ℝ) 2) (μ j)
    (hx : ∀ t ≥ 0, Measurable[ℱ t] (X t)) :
    Predictable ℱ (forecast ha μ j X) := by
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  have hm := Cut.pred_time ℱ
  exact Physical.mM ((sample_meas ha μ j hx).comp measurable_fst)
    ((hm.sub ((mpast ha μ j).comp hm)).comp measurable_fst) measurable_snd

def recover (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (X : Path Ω) : Density Ω :=
  fun t w x => max (liminf (fun j => forecast ha μ j X t w x) atTop) 0

lemma recover_pred (ha : a ∈ Ioo (1:ℝ) 2) (μ) (hx : ∀ t ≥ 0, Measurable[ℱ t] (X t)) :
    Predictable ℱ (recover ha μ X) := by
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  exact (Measurable.liminf (fun j => show Measurable
    (fun p : (ℝ × Ω) × ℝ => forecast ha μ j X p.1.1 p.1.2 p.2) from
      forecast_pred ha μ j hx)).max measurable_const

end StableHeat.Joint
