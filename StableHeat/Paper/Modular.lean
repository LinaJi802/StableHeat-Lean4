import StableHeat.Stop.Closed

/-! The usual quadratic/linear modular for compensated point-process integrals. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}


def smallLarge (v : ℝ) := min (v^2) |v|

lemma toll_smallLarge (v : ℝ) : toll v ≤ smallLarge v :=
  le_min ((Jet.κ_cost (abs_nonneg v)).trans
    ((Jet.cost_sq (abs_nonneg v)).trans_eq (sq_abs v))) (toll_le v)

lemma smallLarge_toll (v : ℝ) : smallLarge v ≤ 4 * toll v := by
  have hs : 0 ≤ 2*(1+|v|)*κ |v| - |v|^2 := by
    apply le_trans (show (0:ℝ) ≤ 2*(1+0)*κ 0 - 0^2 by simp)
    apply inc_of_hasDeriv (f := fun x => 2*(1+x)*κ x - x^2)
      (abs_nonneg v) (by unfold κ; fun_prop)
    intro x _
    have h : HasDerivAt κ (1-exp (-x)) x := by
      apply ((((hasDerivAt_id' x).neg.exp).sub_const 1).add (hasDerivAt_id' x)).congr_deriv
      simp only [Pi.neg_apply]
      ring
    refine ⟨_,((((hasDerivAt_id' x).const_add 1).const_mul 2).mul h).sub
      ((hasDerivAt_id' x).pow 2),?_⟩
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at he
    norm_num
    linarith [κ_nn x]
  unfold smallLarge toll
  have hv := abs_nonneg v
  rcases le_total |v| 1 with he|he
  · refine (min_le_left _ _).trans ?_
    rw [← sq_abs v]
    nlinarith [κ_nn |v|]
  · refine (min_le_right _ _).trans ?_
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le he)
    nlinarith [κ_nn |v|]

lemma smallLarge_cont : Continuous smallLarge := by unfold smallLarge; fun_prop

lemma smallLarge_int {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ}
    (hf : Measurable f) :
    Integrable (fun x => smallLarge (f x)) μ ↔ Integrable (fun x => toll (f x)) μ := by
  refine ⟨fun hi => toll_domain hf hi (ae_of_all _ fun _ => toll_smallLarge _),fun hi => ?_⟩
  apply (hi.const_mul 4).mono' (smallLarge_cont.measurable.comp hf).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [comp_apply,norm_eq_abs,abs_of_nonneg ((toll_nn _).trans (toll_smallLarge _))]
    exact smallLarge_toll _

structure FiniteAction (P : Measure Ω) (a : ℝ) (F : Field Ω) : Prop where
  meas : Measurable (uncurry F)
  finite : ∀ᵐ w ∂P, Integrable (fun p => toll (F w p)) (intensity a)

lemma FiniteAction.at_mark (h : FiniteAction P a F) (w) : Measurable (F w) :=
  h.meas.comp measurable_prodMk_left

lemma Elementary.finiteAction (h : Elementary N b t s F X V) : FiniteAction P a F :=
  ⟨h.plan.measurable,ae_of_all _ fun w => (h.properties w).2.2.1⟩

lemma FiniteAction.diff (h : FiniteAction P a F) (k : FiniteAction P a G) :
    FiniteAction P a (fun w p => F w p - G w p) :=
  ⟨h.meas.sub k.meas,by
    filter_upwards [h.finite,k.finite] with w hi hj
    exact mod_int (h.at_mark w) (k.at_mark w) hi hj⟩

lemma FiniteAction.neg (h : FiniteAction P a F) :
    FiniteAction P a (fun w p => -F w p) := by
  refine ⟨h.meas.neg,?_⟩
  simpa only [toll,abs_neg] using h.finite

lemma FiniteAction.add (h : FiniteAction P a F) (k : FiniteAction P a G) :
    FiniteAction P a (fun w p => F w p + G w p) := by
  simpa only [sub_neg_eq_add] using h.diff k.neg

omit m in
lemma charge_flip (a) (F G : Field Ω) (w) : charge a F G w = charge a G F w := by
  simp only [charge,toll,abs_sub_comm (F w _) (G w _)]

lemma charge_tri (h : FiniteAction P a F) (k : FiniteAction P a G)
    (l : FiniteAction P a H) :
    ∀ᵐ w ∂P, charge a F H w ≤ 4*(charge a F G w + charge a G H w) := by
  filter_upwards [(h.diff k).finite,(k.diff l).finite] with w hi hj
  exact (mod_tri (h.at_mark w) (l.at_mark w) (as_budget hi) (as_budget hj)).le

end StableHeat.Poisson

