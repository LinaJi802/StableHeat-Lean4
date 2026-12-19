import StableHeat.Regular.Compensator

/-! Tested compensated equation and backward heat martingale identity. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

open Function
variable {B : ℝ}

lemma moving_equation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (h : Moving t F G)
    (hm : Measurable (uncurry F)) (hB : ∀ r x, |F r x| ≤ B) :
    ∀ᵐ ω ∂base a, eval (state a d μ t ω) (F t) - eval (state a d μ s ω) (F s) -
      (∫ r in Ioc s t, eval (state a d μ r ω) (G r)) =
        centered a (reward a d μ s t F) ω := by
  have hi := reward_aware ha hd μ hs hst hm hB
  filter_upwards [good ha hd μ,hi.compensation.1,compensation ha hd μ hs hst hm hB]
    with ω hw hj hk
  have hl := hw.line (zero_lt_one.trans ha.1) hd.le h hs hst
  have he := integral_add hl.int hk.1
  simp only [slope,sub_add_cancel] at he
  rw [hl.inc,he,centered,sumN,hk.2,hw.reward_sum hs _ hj]
  unfold slope
  ring

lemma weak (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    ∀ᵐ ω ∂base a, eval (state a d μ t ω) f - eval (state a d μ s ω) f -
      drift (state a d μ) f ω s t = centered a (reward a d μ s t (fun _ => f)) ω := by
  obtain ⟨B,hB⟩ := hf.bb.bound
  filter_upwards [moving_equation ha hd μ hs hst (Moving.static hf t)
    (hf.bb.meas.comp measurable_snd) (fun _ => hB)] with ω hw
  simp only [eval_scale,integral_const_mul] at hw
  exact hw

def backwards (t : ℝ) (f : ℝ → ℝ) (r : ℝ) := P (t-r) f
lemma back_meas (hm : Measurable f) (t) : Measurable (uncurry (backwards t f)) :=
  param_P (F := fun _ => f) (measurable_const.sub measurable_fst) measurable_snd
    (hm.comp measurable_snd)

def increment (a d : ℝ) (μ : State) (s t : ℝ) (f : ℝ → ℝ) (ω : World) :=
  eval (state a d μ t ω) f - eval (state a d μ s ω) (P (t-s) f)

lemma back_aware (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    Aware a (reward a d μ s t (backwards t f)) := by
  obtain ⟨B,hB⟩ := hf.bound
  exact reward_aware ha hd μ hs hst (back_meas hf.meas t) fun _ => P_bound hB _

lemma mild (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    increment a d μ s t f =ᵐ[base a] centered a (reward a d μ s t (backwards t f)) := by
  obtain ⟨B,hB⟩ := hf.bound
  filter_upwards [moving_equation ha hd μ hs hst (Moving.backward hf t)
    (back_meas hf.meas t) (fun _ => P_bound hB _)] with ω hw
  simpa only [sub_self,P_zero,SPDE.eval,integral_zero,sub_zero] using! hw

lemma increment_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    Integrable (increment a d μ s t f) (base a) :=
  (back_aware ha hd μ hs hst hf).centered_int.congr (mild ha hd μ hs hst hf).symm

theorem martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) {A : Set World} (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, increment a d μ s t f ω ∂base a) = 0 := by
  rw [integral_congr_ae (ae_restrict_of_ae (mild ha hd μ hs hst hf))]
  exact (back_aware ha hd μ hs hst hf).conditional
    (fun _ _ hp => ite_eq_right fun h => h.1.not_ge hp) hA

end StableHeat.Cut
