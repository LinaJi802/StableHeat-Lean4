import StableHeat.Stop.Graph

/-! Closure under dominated convergence of the integrands and pointwise convergence of the integrals. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function Joint
variable {X Y V : Ω → ℝ} {H : ℕ → Field Ω} {Z : ℕ → Ω → ℝ} {ε C : ℝ}


variable {B : Ω × Mark → ℝ} [IsProbabilityMeasure P]

lemma Graph.closed (h : Graph N b s t F X H Z B) (ht : s ≤ t) :
    IsIntegral N b s t F X := by
  let _ := N.complete
  have hm : Measurable X := (measurable_lim (Y := Z) (P := P)
    (fun n => ((h.step n).adapted ht).1) h.tends).mono (ℱ.le _) le_rfl
  have hi : Integrable X P := by
    obtain ⟨G,Y,V,hg,hc⟩ := h.reached 1 one_pos
    have hb := h.compare hg hc one_pos
    have hj : Integrable (X-Y) P := hb.int.mono'
      (hm.sub ((hg.adapted ht).1.mono (ℱ.le _) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun w => (norm_eq_abs _).le)
    simpa only [sub_add_cancel] using hj.add hg.centered.1
  refine Poisson.closed ht h.meas h.cost hm hi ?_
  intro η hη
  obtain ⟨r,hr,hη⟩ := small_real hη
  let e := r/8
  have he : 0 < e := by unfold e; positivity
  let c := r/(4*(1+e⁻¹))
  have hc : 0 < c := by unfold c; positivity
  have hcr : c ≤ r := div_le_self hr.le (by linarith [inv_pos.mpr he])
  obtain ⟨G,Y,V,hg,hc'⟩ := h.reached c hc
  have h₁ : Budget (P.prod (intensity a)) (fun q => toll (F q.1 q.2-G q.1 q.2)) r := by
    refine ⟨ae_of_all _ fun _ => toll_nn _,mod_int h.meas hg.plan.measurable h.cost
      (toll_int (hg.plan.int P)),?_⟩
    simp_rw [toll,abs_sub_comm (F _ _)]
    exact hc'.le.trans hcr
  have h₂ := h.compare hg hc' he
  have heq : 4*e+2*(1+e⁻¹)*c = r := by
    have hj : 1+e⁻¹ ≠ 0 := by positivity
    unfold c
    field_simp
    unfold e
    ring
  refine ⟨_,_,_,hg,h₁.cap.trans hη,le_trans ?_ hη⟩
  simp only [dev,Real.eNorm_eq_ofReal_abs]
  exact (h₂.bigger heq.le).cap

end StableHeat.Poisson

