import StableHeat.Factor.Cap

/-! Combining weights by adding logarithmic derivatives. Deterministic discounts pay for a bounded extra rate. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


def Action (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ) (B A : Ω × ℝ → ℝ) :=
  Multiplier P ℱ s t B (fun w => B w * A w)

namespace Action
omit [IsProbabilityMeasure P]

lemma of_const (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ) {f : Ω → ℝ}
    (hm : Measurable[ℱ s] f) (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    Action P ℱ s t (fun w => f w.1) 0 :=
  (Multiplier.const P ℱ s t hm hb).change (by simp)

lemma mul (h : Action P ℱ s t B A) (k : Action P ℱ s t B' A') (hst : s ≤ t) :
    Action P ℱ s t (fun w => B w * B' w) (fun w => A w + A' w) :=
  (Multiplier.mul h k hst).change (fun w => by ring)

lemma on (h : Action P ℱ s t B A) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    Action P ℱ a b B A := Multiplier.on h ha hab hb

end Action
namespace Action
lemma kill (h : Meter P ℱ s t A) : Action P ℱ s t (live s A) (fun w => -A w) :=
  (live_mul h).change (fun w => by ring)

lemma lift (h : Meter P ℱ s t A) (L) (hc : 0 ≤ c) :
    Action P ℱ s t (raiseWeight L c s A) (reprieve L c s A) := h.lift L hc

end Action

def discount (t : ℝ) (f : ℝ → ℝ) (r : ℝ) := exp (-(∫ z in Ioc r t, f z))
lemma disc_le (hf : ∀ r ∈ Ioc s t, 0 ≤ f r) (hr : s ≤ r) : discount t f r ≤ 1 := by
  rw [discount,exp_le_one_iff,neg_nonpos]
  exact setIntegral_nonneg measurableSet_Ioc fun _ hz => hf _ (Ioc_subset_Ioc_left hr hz)
@[simp] lemma disc_end (t f) : discount t f t = 1 := by simp [discount]

lemma disc_meas (t : ℝ) (hf : Measurable f) : Measurable (discount t f) :=
  (time_integral (hf.comp (measurable_snd (α := ℝ))) measurable_id' measurable_const).neg.exp

lemma disc_scalar (hst : s ≤ t) (hn : ∀ r ∈ Ioc s t, 0 ≤ f r) (hi : IntegrableOn f (Ioc s t)) :
    Scalar s t (discount t f) (fun r => discount t f r * f r) := by
  let F := fun r => (0:ℝ) - ∫ v in Ioc r t, f v
  have hh : Scalar s t F f := Scalar.tail hi hst 0
  have hl : LipschitzOnWith 1 exp (Iic 0) :=
    (convex_Iic (0:ℝ)).lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ =>
      Real.differentiableAt_exp) fun x hx => by
      rw [Real.deriv_exp]
      exact_mod_cast (show ‖exp x‖ ≤ 1 by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr hx)
  have he (r) : discount t f r = exp (F r) := by simp [discount,F]
  have ha := hl.comp_absolutelyContinuousOnInterval (g := F)
    (by
      rw [uIcc_of_le hst]
      intro r hr
      exact exp_le_one_iff.mp (by rw [← he]; exact disc_le hn hr.1)) hh.ac
  refine ⟨ha.congr (fun r _ => (he r).symm),?_⟩
  filter_upwards [hh.diff] with r hr
  rw [show discount t f = fun u => exp (F u) from funext he]
  exact hr.exp

omit [IsProbabilityMeasure P] in
lemma discount_action (P : Measure Ω) (ℱ : Filtration ℝ m)
    (hst : s ≤ t) (hm : Measurable f) (hn : ∀ r ∈ Ioc s t, 0 ≤ f r)
    (hi : IntegrableOn f (Ioc s t)) :
    Action P ℱ s t (fun w => discount t f w.2) (fun w => f w.2) := by
  have hs := disc_scalar hst hn hi
  have hd := disc_meas t hm
  refine ⟨hd.comp measurable_snd,fun r _ => measurable_const (a := discount t f r),fun r _ => measurable_const (a := discount t f r * f r),
    ⟨1,zero_le_one,ae_of_all _ fun _ r hr => ?_⟩,
    ⟨1,(hd.comp measurable_snd).mul (hm.comp measurable_snd),ae_of_all _ fun _ => ?_⟩,
    ae_of_all _ fun _ => hs⟩
  · rw [discount,abs_of_pos (exp_pos _)]; exact disc_le hn hr.1
  · refine ⟨hs.int hst,?_⟩
    change (∫ r in Ioc s t, |discount t f r * f r|) ≤ 1
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun r => discount t f r * f r)
      (fun r hr => abs_of_nonneg (mul_nonneg (exp_pos _).le (hn r hr))),hs.integral hst,disc_end]
    exact sub_le_self _ (exp_pos _).le

end StableHeat.Growth
