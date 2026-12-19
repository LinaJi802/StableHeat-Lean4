import checks.MovingPath
import StableHeat.Restart.Insert
import StableHeat.Regular.Stochastic
import StableHeat.Weight.Param

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


/-- At a candidate mark, the argument before insertion is evaluated in the
original configuration. This differs from the actual post-jump integrand. -/
def pre (a d : ℝ) (μ : State) (T : ℝ) (F : ℝ → ℝ → ℝ) (ω : World) (p : Mark) :=
  value a d μ F ω p.1 * (exp (-reward a d μ 0 T F ω p) - 1)

lemma insert_state (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ ω)
    (ht : 0 < p.1) (hz : 0 ≤ p.2.2) :
    state a d μ p.1 (mark a ω p) =
      place (state a d μ p.1 ω) p.2.1 (size a d μ ω p) := by
  let η := place (state a d μ p.1 ω) p.2.1 (size a d μ ω p)
  have he : rawState a d μ p.1 (mark a ω p) = (η : Measure ℝ) := by
    unfold η
    rw [place_raw,size_J ha hd,hw.raw ha hd,raw_insert _ _ _ _ ht,
      show bill a d μ ω p = _ from jump_real ha hd hz (hw.finite_limit ha hd _ _)]
    rfl
  apply FiniteMeasure.toMeasure_injective
  rw [state,he]
  exact trimState_eq _ (measure_lt_top (η : Measure ℝ) _)

lemma insert_value (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ ω)
    (hm : Moving T F G) (hz : 0 ≤ p.2.2) :
    post a d μ T F (mark a ω p) p = pre a d μ T F ω p := by
  by_cases ht : p.1 ∈ Ioc 0 T
  · unfold post pre value transform
    rw [insert_state ha hd hw ht.1 hz, place_eval _ _ (size_nn _ _ _ _ _) (hm.bb _)]
    simp only [reward,ite_eq_left ht,size,bill_insert,neg_add,exp_add]
    generalize -eval (state a d μ p.1 ω) (F p.1) = u
    generalize (bill a d μ ω p).toReal * F p.1 p.2.1 = v
    have h : exp (-v) * exp v = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    linear_combination -exp u * h
  · simp [post,pre,reward,ht]

lemma mvalue (a d μ) (hm : Measurable (Function.uncurry F))
    {E : Type*} [MeasurableSpace E] {w : E → World} {r : E → ℝ}
    (hw : Measurable w) (hr : Measurable r) :
    Measurable (fun i => value a d μ F (w i) (r i)) :=
  (Physical.param_eval (mstate a d μ hr hw) (f := fun i => F (r i))
    (hm.comp ((hr.comp measurable_fst).prodMk measurable_snd))).neg.exp

lemma mpost (a d μ T) (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (post a d μ T F)) :=
  (mvalue a d μ hm measurable_fst measurable_snd.fst).mul
    (measurable_const.sub (mreward a d μ 0 T hm).exp)

lemma mpre (a d μ T) (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (pre a d μ T F)) :=
  (mvalue a d μ hm measurable_fst measurable_snd.fst).mul
    ((mreward a d μ 0 T hm).neg.exp.sub measurable_const)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.insert_value
#print axioms StableHeat.Cut.Laplace.mvalue

