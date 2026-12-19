import StableHeat.Ito.Mild
/-! Telescoping starting after an arbitrary time. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Grid
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {s t b T c : ℝ} {f : Ω × ℝ → ℝ} {x y : ℝ}

lemma Increment.glue (h : Increment P s b f x) (k : Increment P b t f y)
    (hs : s ≤ b) (ht : b ≤ t) : Increment P s t f (x+y) := by
  have e : clock P s t = clock P s b + clock P b t := by
    unfold clock
    rw [← Ioc_union_Ioc_eq_Ioc hs ht,Measure.restrict_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,Measure.prod_add]
  exact ⟨by rw [e,integrable_add_measure]; exact ⟨h.int,k.int⟩,
    by rw [e,integral_add_measure h.int k.int,h.value,k.value]⟩

theorem telescope_from {F : Cell Ω} {G : ℝ → ℝ}
    (h : ∀ a ≥ c, ∀ b ≥ a, b ≤ T → Increment P a b (F a b) (G b - G a))
    (hs : c ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Increment P s t (inspect F n s t) (G t - G s) := by
  induction n generalizing s t with
  | zero => exact h s hs t hst ht
  | succ n ih =>
    have hl : s ≤ (s+t)/2 := by linarith
    have hr : (s+t)/2 ≤ t := by linarith
    have he : Increment P s ((s+t)/2) (inspect F (n+1) s t) (G ((s+t)/2) - G s) := by
      refine (ih hs hl (hr.trans ht)).congr ?_ rfl
      filter_upwards [clock_time P s ((s+t)/2)] with w hw
      simp only [inspect,cell,ite_eq_left hw.2]
    have hf : Increment P ((s+t)/2) t (inspect F (n+1) s t) (G t - G ((s+t)/2)) := by
      refine (ih (hs.trans hl) hr ht).congr ?_ rfl
      filter_upwards [clock_time P ((s+t)/2) t] with w hw
      simp only [inspect,cell,ite_eq_right hw.1.not_ge]
    exact (he.glue hf hl hr).congr .rfl (by ring)

end Dynkin
end StableHeat.SPDE

