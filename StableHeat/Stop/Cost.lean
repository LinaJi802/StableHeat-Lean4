import StableHeat.Stop.Algebra

/-! Limits in the modular for dominated pointwise convergence. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function Joint
variable {X Y V : Ω → ℝ} {H : ℕ → Field Ω} {Z : ℕ → Ω → ℝ} {ε C : ℝ}


section
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g B : E → ℝ} {u : ℕ → E → ℝ}

lemma toll_domain (hm : Measurable f) (hi : Integrable B μ)
    (hb : ∀ᵐ x ∂μ, toll (f x) ≤ B x) : Integrable (fun x => toll (f x)) μ := by
  apply hi.mono' (toll_cont.measurable.comp hm).aestronglyMeasurable
  simpa only [comp_apply,norm_eq_abs,abs_of_nonneg (toll_nn _)] using hb

lemma toll_bound_limit (hb : ∀ n, ∀ᵐ x ∂μ, toll (u n x) ≤ B x)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, toll (f x) ≤ B x := by
  filter_upwards [ae_all_iff.mpr hb,he] with x hx hl
  exact le_of_tendsto' (toll_cont.continuousAt.tendsto.comp hl) hx

lemma toll_convergence (hm : ∀ n, Measurable (u n)) (hi : Integrable B μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, toll (u n x) ≤ B x)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : Measurable g) (hj : Integrable (fun x => toll (g x)) μ) :
    Tendsto (fun n => ∫ x, toll (u n x-g x) ∂μ) atTop (𝓝 (∫ x, toll (f x-g x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (toll_cont.measurable.comp ((hm n).sub hg)).aestronglyMeasurable) ((hi.add hj).const_mul 4)
    (fun n => ?_) ?_
  · filter_upwards [hb n] with x hx
    rw [norm_eq_abs,abs_of_nonneg (toll_nn _)]
    exact (toll_sub _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) (by norm_num))
  · filter_upwards [he] with x hx
    exact toll_cont.continuousAt.tendsto.comp (hx.sub_const (g x))

lemma fatou_eventual (hi : ∀ n, Integrable (u n) μ) (hn : ∀ n x, 0 ≤ u n x)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hc : ∀ᶠ n in atTop, (∫ x, u n x ∂μ) ≤ C) : Budget μ f C := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hc
  have hu := fatou_bound (Y := fun n => u (n+k)) (X := f) (fun _ => hi _)
    (fun n => ae_of_all _ (hn _))
    (he.mono fun _ h => h.comp (tendsto_add_atTop_nat k))
    (fun n => hk _ (Nat.le_add_left _ _))
  exact ⟨he.mono fun x h => ge_of_tendsto' h (fun n => hn n x),hu.1,hu.2⟩

end

def Reached (N : Noise a P ℱ) (b : Prop) (s t : ℝ) (F : Field Ω) :=
  ∀ ε : ℝ, 0 < ε → ∃ G Y V, Elementary N b t s G Y V ∧
    (∫ q, toll (G q.1 q.2 - F q.1 q.2) ∂P.prod (intensity a)) < ε

lemma IsIntegral.reached (h : IsIntegral N b s t F X) (hg : Measurable (uncurry G))
    (hi : Integrable (fun p => toll (uncurry G p)) (P.prod (intensity a)))
    (he : (∫ q, toll (F q.1 q.2-G q.1 q.2) ∂P.prod (intensity a)) < ε) :
    ∃ H Y V, Elementary N b t s H Y V ∧
      (∫ q, toll (H q.1 q.2 - G q.1 q.2) ∂P.prod (intensity a)) < ε := by
  obtain ⟨e⟩ := h
  obtain ⟨B,hB,hb⟩ := e.fieldDom
  have hh := toll_convergence (f := uncurry F) (fun n => (e.simple n).plan.measurable)
    hB hb e.fieldLimit hg hi
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds he)).exists
  exact ⟨_,_,_,e.simple n,hn⟩

end StableHeat.Poisson

