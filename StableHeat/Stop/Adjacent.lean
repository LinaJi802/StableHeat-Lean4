import StableHeat.Stop.Round

/-! Additivity and right continuity of the two sides of the weak equation. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open SPDE.Grid Function
variable {Ω : Type*} 
  {X : Path Ω} {u : Density Ω} {σ : Ω → ℝ} {v b : ℝ}


lemma source_join (a u f) (w : Ω) (p : Mark) (hs : s ≤ r) (ht : r ≤ t) :
    source a u f s r w p + source a u f r t w p = source a u f s t w p := by
  unfold source shape
  simp only [mem_Ioc]
  split_ifs <;> first | ring1 | grind

@[simp] lemma source_void (a u f s) (w : Ω) : source a u f s s w = fun _ => 0 := by
  ext; simp [source,shape]

@[simp] lemma output_void (X f s) (w : Ω) : output X f s s w = 0 := by simp [output,drift]

lemma output_join (f : ℝ → ℝ) (hf : Test f) {w : Ω} (h : IsCadlag (fun r => X (max r 0) w))
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    output X f s r w + output X f r t w = output X f s t w := by
  have he := setIntegral_union (f := fun v => eval (X v w) (lap f))
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (along hf.eval_lap_cont h hs r) (along hf.eval_lap_cont h (hs.trans hr) t)
  rw [Ioc_union_Ioc_eq_Ioc hr ht] at he
  unfold output drift
  rw [he]
  ring

lemma output_right (hf : Test f) {w : Ω} (h : IsCadlag (fun r => X (max r 0) w))
    (hs : 0 ≤ s) {b : ℝ} (hb : b ∈ Icc s t) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc s t)
    (hl : Tendsto u atTop (𝓝[≥] b)) :
    Tendsto (fun n => output X f s (u n) w) atTop (𝓝 (output X f s b w)) := by
  have he := (isRightContinuous_iff_continuousWithinAt_Ici.mp
    (h.continuous_comp hf.eval_cont).isRightContinuous b).tendsto.comp hl
  simp only [comp_def,max_eq_left (hs.trans hb.1),max_eq_left (hs.trans (hu _).1)] at he
  have hi := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (along hf.eval_lap_cont h hs t))
  have hk : Tendsto u atTop (𝓝[Icc s t] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.mono_right nhdsWithin_le_nhds,Eventually.of_forall hu⟩
  exact (he.sub_const (eval (X s w) f)).sub (((hi b hb).tendsto.comp hk).const_mul (1/2:ℝ))

lemma split_source (a u f) (w : Ω) (p : Mark) (hs : s ≤ r) :
    source a u f s (min r b) w p + source a u f r (max r b) w p =
      source a u f s b w p := by
  rcases le_total r b with h|h
  · rw [min_eq_left h,max_eq_right h]; exact source_join _ _ _ _ _ hs h
  · simp [min_eq_right h,max_eq_left h]

lemma split_output (hf : Test f) {w : Ω} (h : IsCadlag (fun r => X (max r 0) w))
    (hs : 0 ≤ s) (hr : s ≤ r) (b) :
    output X f s (min r b) w + output X f r (max r b) w = output X f s b w := by
  rcases le_total r b with he|he
  · rw [min_eq_left he,max_eq_right he]; exact output_join f hf h hs hr he
  · simp [min_eq_right he,max_eq_left he]

end StableHeat.Joint

