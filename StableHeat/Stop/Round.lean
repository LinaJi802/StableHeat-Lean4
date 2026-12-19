import StableHeat.Stop.Closed

/-! Dyadic upper approximation of a stopping time inside an arbitrary interval. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open SPDE.Grid Function
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω} {N₀ : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {σ : Ω → ℝ} {v b : ℝ}


def upperTime : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0,s,t,v => if v ≤ s then s else t
  | n+1,s,t,v => if v ≤ (s+t)/2 then upperTime n s ((s+t)/2) v
                  else upperTime n ((s+t)/2) t v

lemma upper_early (n) (hst : s ≤ t) (hv : v ≤ s) : upperTime n s t v = s := by
  induction n generalizing t with
  | zero => simp [upperTime,hv]
  | succ n ih =>
    rw [upperTime,ite_eq_left (show v ≤ (s+t)/2 by linarith),ih (by linarith)]

lemma upper_late (n) (hst : s ≤ t) (hv : t < v) : upperTime n s t v = t := by
  induction n generalizing s with
  | zero => simp [upperTime,not_le.mpr (hst.trans_lt hv)]
  | succ n ih =>
    rw [upperTime,ite_eq_right (show ¬v ≤ (s+t)/2 by linarith),ih (by linarith)]

lemma upper_cell (n) (hv : v ∈ Ioc s t) : upperTime n s t v = (cell n s t v).2 := by
  induction n generalizing s t with
  | zero => simp [upperTime,cell,not_le.mpr hv.1]
  | succ n ih =>
    rw [upperTime,cell]
    split
    next h => exact ih ⟨hv.1,h⟩
    next h => exact ih ⟨not_le.mp h,hv.2⟩

lemma upper_mem (n) (hst : s ≤ t) (v) : upperTime n s t v ∈ Icc s t := by
  rcases le_or_gt v s with h|h
  · rw [upper_early _ hst h]; exact left_mem_Icc.mpr hst
  rcases le_or_gt v t with h'|h'
  · rw [upper_cell n (show v ∈ Ioc s t from ⟨h,h'⟩)]
    exact (cells n ⟨h,h'⟩).2
  rw [upper_late _ hst h']; exact right_mem_Icc.mpr hst

lemma upper_split (n) (hst : s ≤ t) (v) :
    upperTime n s ((s+t)/2) v = min ((s+t)/2) (upperTime (n+1) s t v) ∧
    upperTime n ((s+t)/2) t v = max ((s+t)/2) (upperTime (n+1) s t v) := by
  have h : s ≤ (s+t)/2 := by linarith
  have h' : (s+t)/2 ≤ t := by linarith
  rw [upperTime]
  split
  next he => rw [upper_early n h' he,min_eq_right (upper_mem n h v).2,
    max_eq_left (upper_mem n h v).2]; trivial
  next he => rw [upper_late n h (not_le.mp he),min_eq_left (upper_mem n h' v).1,
    max_eq_right (upper_mem n h' v).1]; trivial

lemma upper_limit (hst : s ≤ t) (v) :
    Tendsto (fun n => upperTime n s t v) atTop (𝓝[≥] (max s (min t v))) := by
  rcases le_or_gt v s with h|h
  · simp only [upper_early _ hst h,max_eq_left ((min_le_right t v).trans h)]
    exact tendsto_const_nhdsWithin (self_mem_Ici)
  rcases le_or_gt v t with h'|h'
  · have hv : v ∈ Ioc s t := ⟨h,h'⟩
    simp only [upper_cell _ hv,min_eq_right h',max_eq_right h.le]
    exact (converges hv).2
  simp only [upper_late _ hst h',min_eq_left h'.le,max_eq_right hst]
  exact tendsto_const_nhdsWithin self_mem_Ici

lemma mupper (n s t) : Measurable (upperTime n s t) := by
  induction n generalizing s t with
  | zero => exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  | succ n ih => exact Measurable.ite measurableSet_Iic (ih _ _) (ih _ _)

end StableHeat.Joint

