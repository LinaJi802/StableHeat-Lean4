import StableHeat.Approx.Series

/-! A quantitative criterion for membership in the compensated integral graph. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function
def toll (x : ℝ) := κ |x|
lemma toll_nn (x) : 0 ≤ toll x := κ_nn _
lemma toll_le (x) : toll x ≤ |x| := by
  unfold toll κ
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))]
lemma toll_cont : Continuous toll := by unfold toll κ; fun_prop

lemma toll_limit {x : ℝ} {y : ℕ → ℝ}
    (h : Tendsto (fun n => toll (x-y n)) atTop (𝓝 0)) : Tendsto y atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hu : 0 < κ ε := by
    unfold κ; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr he.ne')]
  filter_upwards [h.eventually (gt_mem_nhds hu)] with n hn
  rw [Real.dist_eq,abs_sub_comm]
  exact lt_of_not_ge fun hh => (show toll (x-y n) < κ ε from hn).not_ge (κ_mono he.le hh)

def gap {S : Type*} [MeasurableSpace S] (μ : Measure S) (f g : S → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (toll (f x - g x)) ∂μ

lemma gap_dev {S : Type*} [MeasurableSpace S] (μ : Measure S) (f g : S → ℝ) :
    gap μ f g ≤ dev μ f g := lintegral_mono fun x => by
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (toll_le _)

lemma Elementary.plan {X V} (h : Elementary N b t s F X V) : Plan a ℱ t s F := by
  induction h with
  | zero => exact .zero _
  | branch B hB _ _ ih ik => exact .branch B hB ih ik
  | cons hs hr ht hf _ _ ih => exact .cons hs hr ht hf ih

lemma gap_series {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} {g : ℕ → S → ℝ}
    (hm : Measurable f) (hi : Integrable (fun x => toll (f x)) μ)
    (hg : ∀ n, Measurable (g n)) (hb : ∀ n, gap μ f (g n) ≤ dime n) :
    (∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      ∃ B, Integrable B μ ∧ ∀ n, ∀ᵐ x ∂μ, toll (g n x) ≤ B x := by
  obtain ⟨B,hB,he⟩ := series (F := fun n x => toll (f x - g n x)) (μ := μ)
    (fun n => toll_cont.measurable.comp (hm.sub (hg n))) (fun _ _ => toll_nn _) hb
  refine ⟨he.mono (fun _ hh => toll_limit hh.2),fun x => 4*(toll (f x) + B x),
    (hi.add hB).const_mul _,fun n => ?_⟩
  filter_upwards [he] with x hx
  have hh := κ_sum (f x) (-(f x - g n x))
  rw [show f x + -(f x-g n x) = g n x by ring,abs_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hx.1 n)) (by norm_num))

lemma closed {X : Ω → ℝ} (hst : s ≤ t) (hm : Measurable (uncurry F))
    (hi : Integrable (fun p => toll (uncurry F p)) (P.prod (intensity a)))
    (hx : Measurable X) (hj : Integrable X P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ G Y V, Elementary N b t s G Y V ∧
      gap (P.prod (intensity a)) (uncurry F) (uncurry G) ≤ ε ∧ dev P X Y ≤ ε) :
    IsIntegral N b s t F X := by
  choose G Y V ha hb hc using fun n => h (dime n) (dime_pos n)
  obtain ⟨h₁,h₂⟩ := dev_series (F := Y) hx hj (fun n =>
    ((ha n).adapted hst).1.mono (ℱ.le _) le_rfl) hc
  have hg : ∀ n, Measurable (uncurry (G n)) := fun n => (ha n).plan.measurable
  obtain ⟨hl,hd⟩ := gap_series (g := fun n => uncurry (G n)) hm hi hg hb
  exact ⟨⟨G,Y,V,ha,hl,hd,h₁,h₂⟩⟩

end StableHeat.Poisson
