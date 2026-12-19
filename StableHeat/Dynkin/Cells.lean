import StableHeat.Dynkin.MovingLimit

/-! Telescoping in a product space with right-closed dyadic cells. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {s t b T : ℝ}

lemma clock_time (P : Measure Ω) (s t) : ∀ᵐ w ∂clock P s t, w.2 ∈ Ioc s t :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

lemma clock_event {E : Ω → Prop} (he : ∀ᵐ ω ∂P, E ω) (s t : ℝ) :
    ∀ᵐ w ∂clock P s t, E w.1 := Measure.quasiMeasurePreserving_fst.ae he

namespace Dynkin

abbrev Cell (Ω : Type*) := ℝ → ℝ → Ω × ℝ → ℝ
def inspect (F : Cell Ω) (n : ℕ) (s t : ℝ) (w : Ω × ℝ) :=
  F (cell n s t w.2).1 (cell n s t w.2).2 w

structure Increment (P : Measure Ω) (s t : ℝ) (F : Ω × ℝ → ℝ) (d : ℝ) : Prop where
  int : Integrable F (clock P s t)
  value : (∫ w, F w ∂clock P s t) = d

variable {f g : Ω × ℝ → ℝ} {x y : ℝ}

lemma Increment.congr (h : Increment P s t f x) (he : f =ᵐ[clock P s t] g) (hd : x = y) :
    Increment P s t g y :=
  ⟨h.int.congr he,(integral_congr_ae he.symm).trans (h.value.trans hd)⟩

lemma Increment.add (h : Increment P s t f x) (k : Increment P s t g y) :
    Increment P s t (fun w => f w + g w) (x+y) :=
  ⟨h.int.add k.int,by rw [integral_add h.int k.int,h.value,k.value]⟩

lemma Increment.sub (h : Increment P s t f x) (k : Increment P s t g y) :
    Increment P s t (fun w => f w - g w) (x-y) :=
  ⟨h.int.sub k.int,by rw [integral_sub h.int k.int,h.value,k.value]⟩

variable [IsProbabilityMeasure P]

lemma Increment.adjacent (h : Increment P s b f x) (k : Increment P b t f y)
    (hs : s ≤ b) (ht : b ≤ t) : Increment P s t f (x+y) := by
  have e : clock P s t = clock P s b + clock P b t := by
    unfold clock
    rw [← Ioc_union_Ioc_eq_Ioc hs ht,Measure.restrict_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,Measure.prod_add]
  exact ⟨by rw [e,integrable_add_measure]; exact ⟨h.int,k.int⟩,
    by rw [e,integral_add_measure h.int k.int,h.value,k.value]⟩

theorem telescope {F : Cell Ω} {G : ℝ → ℝ}
    (h : ∀ a ≥ 0, ∀ b ≥ a, b ≤ T → Increment P a b (F a b) (G b - G a))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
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
    exact (he.adjacent hf hl hr).congr .rfl (by ring)

end Dynkin
end StableHeat.SPDE
