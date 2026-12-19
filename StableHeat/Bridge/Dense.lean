import StableHeat.Bridge.Window

/-! Every predictable field with finite modular admits schedules respecting any prescribed positivity. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}


open Function Joint
variable {ε : ℝ} [IsProbabilityMeasure P]

lemma Known.modular (h : Known ℱ F) (hs : 0 ≤ s) (ht : s ≤ t)
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)))
    (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0) (he : 0 < ε) :
    ∃ G, Plan a ℱ t s G ∧ Budget (P.prod (intensity a))
      (fun q => toll (F q.1 q.2 - G q.1 q.2)) ε := by
  have hp : 0 < ε/8 := by positivity
  have hh := ENNReal.ofReal_pos.mpr hp
  obtain ⟨n,hn⟩ := ((window_gap a h.meas hi hu).eventually (ge_mem_nhds hh)).exists
  have hd := window_box a s t n
  have hk := h.withinBox hd.measurable
  have hb := box_int h.meas hd hi
  have hz (w) (p : Mark) (hp : p.1 ∉ Ioc s t) : Poisson.withinBox F (window a s t n) w p = 0 :=
    indicator_of_notMem (fun hw => hp (hd.time _ hw)) _
  obtain ⟨G,hG,hg⟩ := hk.dense hs ht hb hz hh
  have h₁ := mod_of_error h.meas hk.meas hp.le hn
  have h₂ := mod_of_error hk.meas hG.measurable hp.le ((gap_dev _ _ _).trans hg.le)
  exact ⟨G,hG,(mod_tri h.meas hG.measurable h₁ h₂).bigger (by linarith)⟩

lemma Known.signed (h : Known ℱ F) (hs : 0 ≤ s) (ht : s ≤ t)
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)))
    (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    (hp : b → ∀ᵐ q ∂P.prod (intensity a), 0 ≤ F q.1 q.2) (he : 0 < ε) :
    ∃ G, Plan a ℱ t s G ∧ (b → ∀ w p, 0 ≤ G w p) ∧
      Budget (P.prod (intensity a)) (fun q => toll (F q.1 q.2 - G q.1 q.2)) ε := by
  obtain ⟨G,hG,hg⟩ := h.modular hs ht hi hu he
  by_cases hb : b
  · have hH := hG.comp (g := fun x => max x 0) (by fun_prop) (by simp)
    refine ⟨_,hH,fun _ _ _ => le_max_right _ _,hg.mono
      (toll_cont.measurable.comp (h.meas.sub hH.measurable)) (ae_of_all _ fun _ => toll_nn _) ?_⟩
    filter_upwards [hp hb] with q hq
    apply κ_mono (abs_nonneg _)
    grind
  exact ⟨G,hG,fun h => (hb h).elim,hg⟩

end StableHeat.Poisson

