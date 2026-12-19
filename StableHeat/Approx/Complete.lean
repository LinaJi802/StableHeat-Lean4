import StableHeat.Approx.Canonical

/-! Agreement of ordinary compensation with the closed stochastic integral on the usual augmentation. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t : ℝ} {F G : Poisson.Field World} {b : Prop}

def project (a : ℝ) := forget (base a)
def pairProj (a : ℝ) := Prod.map (project a) (id : Mark → Mark)

lemma preserve (a) : MeasurePreserving (project a) (base a).completion (base a) :=
  completion_preserves _
lemma preserve_pair (a) : MeasurePreserving (pairProj a)
    ((base a).completion.prod (intensity a)) (coins a) :=
  (preserve a).prod (MeasurePreserving.id _)

lemma signed (h : Aware a F) (hm : Known (flow a) F)
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    (hp : b → ∀ ω p, 0 ≤ F ω p) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ G, Plan a (flow a) t s G ∧ (b → ∀ ω p, 0 ≤ G ω p) ∧
      dev (coins a) (uncurry F) (uncurry G) < ε := by
  obtain ⟨G,hg,hg'⟩ := hm.dense (P := base a) (a := a) hs ht h.int hu he
  by_cases hb : b
  · refine ⟨_,hg.comp (g := fun x => max x 0) (by fun_prop) (by simp),
      fun _ _ _ => le_max_right _ _,lt_of_le_of_lt (lintegral_mono fun p => ?_) hg'⟩
    simp only [uncurry,Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (G p.1 p.2) with h'|h'
    · rw [max_eq_left h']
    · rw [max_eq_right h',sub_zero,abs_of_nonneg (hp hb _ _)]
      exact ENNReal.ofReal_le_ofReal ((le_sub_iff_add_le.mpr (add_le_of_nonpos_right h')).trans (le_abs_self _))
  · exact ⟨G,hg,fun e => (hb e).elim,hg'⟩

theorem Aware.stochastic (h : Aware a F) (hm : Known (flow a) F)
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    (hp : b → ∀ ω p, 0 ≤ F ω p) :
    IsIntegral (noise a) b s t (F ∘ project a) (centered a F ∘ project a) := by
  have hμ := preserve_pair a
  have hν := preserve a
  have hi := (hμ.integrable_comp h.int.aestronglyMeasurable).mpr h.int
  refine Poisson.closed ht (h.meas.comp hμ.measurable) (toll_int hi)
    (h.centered_meas.comp hν.measurable)
    ((hν.integrable_comp h.centered_int.aestronglyMeasurable).mpr h.centered_int) ?_
  intro ε he
  obtain ⟨G,hG,hn,hg⟩ := signed h hm hs ht hu hp (ENNReal.half_pos he.ne')
  have hk := aware_plan hG
  have hpu : Plan a (augment (base a) (flow a)) t s (G ∘ project a) :=
    hG.pull (augment_adapted _ _)
  obtain ⟨Y,V,hY⟩ := hpu.realize_sign (noise a) (b := b) (fun hb _ => hn hb _)
  refine ⟨_,_,_,hY,(gap_dev _ _ _).trans ?_,?_⟩
  · have h₁ : StableHeat.dev ((base a).completion.prod (intensity a))
        (uncurry (F ∘ project a)) (uncurry (G ∘ project a)) =
        StableHeat.dev (coins a) (uncurry F) (uncurry G) :=
      hμ.lintegral_comp (h.meas.sub hk.meas).eNorm
    rw [h₁]
    exact hg.le.trans ENNReal.half_le_self
  · have h₂ : StableHeat.dev (base a).completion (centered a F ∘ project a) Y =
        StableHeat.dev (base a) (centered a F) (centered a G) := by
      refine Eq.trans ?_ (hν.lintegral_comp (h.centered_meas.sub hk.centered_meas).eNorm)
      refine lintegral_congr_ae ?_
      filter_upwards [hY.ordinary] with ω hw
      exact congrArg (fun x => ‖centered a F (project a ω) - x‖ₑ) hw.2.2
    rw [h₂]
    exact (h.dev hk).trans ((mul_le_mul_right hg.le _).trans_eq
      (ENNReal.mul_div_cancel (by norm_num) (by norm_num)))

end StableHeat.Cloud
