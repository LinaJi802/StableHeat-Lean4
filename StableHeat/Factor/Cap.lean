import StableHeat.Factor.Compose

/-! A bounded compensating exponential and both auxiliary powers. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


def boost (L x : ℝ) := (exp (-x)+exp (-L))⁻¹
def drag (L x : ℝ) := exp (-L)*boost L x
lemma boost_pos (L x) : 0 < boost L x := by unfold boost; positivity
lemma boost_le (L x) : boost L x ≤ exp L := by
  rw [boost,inv_le_iff_one_le_mul₀ (by positivity)]
  rw [mul_add,← exp_add L (-L),add_neg_cancel,exp_zero]
  exact le_add_of_nonneg_left (by positivity)
lemma drag_mem (L x) : drag L x ∈ Icc (0:ℝ) 1 := by
  have := boost_pos L x
  refine ⟨mul_nonneg (exp_pos _).le this.le,
    (mul_le_mul_of_nonneg_left (boost_le L x) (exp_pos (-L)).le).trans_eq ?_⟩
  rw [← exp_add,neg_add_cancel,exp_zero]

lemma boost_initial (hl : 0 ≤ L) : boost L 0 ∈ Icc (1/2:ℝ) 1 := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  rw [boost,neg_zero,exp_zero,← one_div]
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_one (by positivity)]; linarith [exp_pos (-L)]

lemma boost_cont (L : ℝ) : Continuous (boost L) := by
  unfold boost; fun_prop (disch := intro x; positivity)

lemma boost_deriv (L x) : HasDerivAt (boost L) (boost L x*(1-drag L x)) x := by
  apply ((((hasDerivAt_id' x).neg.exp).add_const (exp (-L))).inv (by dsimp; positivity)).congr_deriv
  simp only [boost,drag,Pi.neg_apply]
  field_simp
  ring

lemma boost_power (L c x : ℝ) :
    HasDerivAt (fun y => (boost L y)^c) (boost L x^c * (c*(1-drag L x))) x := by
  have hp := boost_pos L x
  apply ((boost_deriv L x).rpow_const (p := c) (.inl hp.ne')).congr_deriv
  rw [rpow_sub hp,rpow_one]
  field_simp

lemma boost_gauge (L : ℝ) (hc : 0 ≤ c) : Gauge (fun y => (boost L y)^c)
    (fun x => boost L x^c * (c*(1-drag L x))) := by
  have hn (x) := (boost_pos L x).le
  have hp (x) := (drag_mem L x).1
  have hh (x) := sub_nonneg.mpr (drag_mem L x).2
  have hi (x) := mul_nonneg (rpow_nonneg (hn x) c) (mul_nonneg hc (hh x))
  have hm := (boost_cont L).rpow_const (fun _ => .inr hc)
  refine ⟨hm,?_,fun x _ => boost_power L c x,⟨(exp L)^c,by positivity,fun x _ => ?_⟩,
    ⟨(exp L)^c*c,by positivity,fun x _ => ?_⟩,.inl fun x _ => hi x⟩
  · unfold drag; have he := (boost_cont L).measurable; fun_prop
  · rw [abs_of_nonneg (rpow_nonneg (hn x) c)]
    exact rpow_le_rpow (hn _) (boost_le L x) hc
  · rw [abs_of_nonneg (hi x)]
    exact mul_le_mul (rpow_le_rpow (hn _) (boost_le L x) hc)
      (mul_le_of_le_one_right hc (sub_le_self _ (hp x))) (mul_nonneg hc (hh _)) (by positivity)

def raiseWeight (L c s : ℝ) (A : Ω × ℝ → ℝ) (w : Ω × ℝ) :=
  boost L (accumulated s A w)^c
def leak (L s : ℝ) (A : Ω × ℝ → ℝ) (w : Ω × ℝ) := drag L (accumulated s A w)
def reprieve (L c s : ℝ) (A : Ω × ℝ → ℝ) (w : Ω × ℝ) :=
  c*(1-leak L s A w)*A w

omit [IsProbabilityMeasure P] in
lemma Multiplier.change (h : Multiplier P ℱ s t B B') (he : ∀ w, B' w = A w) :
    Multiplier P ℱ s t B A := (funext he : B' = A) ▸ h

lemma Meter.lift (h : Meter P ℱ s t A) (L : ℝ) (hc : 0 ≤ c) :
    Multiplier P ℱ s t (raiseWeight L c s A)
      (fun w => raiseWeight L c s A w * reprieve L c s A w) :=
  (h.adjust (boost_gauge L hc)).change (fun _ => mul_assoc _ _ _)

end StableHeat.Growth
