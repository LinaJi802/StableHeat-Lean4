import checks.CutNoiseLaw


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

lemma psi_meas (a d : ℝ) : Measurable (ψ a d) := by
  have hm : Measurable (fun q : ℝ × ℝ => Poisson.κ (q.1 * max (q.2-d) 0)) := by
    unfold Poisson.κ
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := nu a)).measurable

lemma discount_meas (a d) (hm : Measurable (uncurry F)) :
    Measurable (uncurry (fun r => discount a d (F r))) := by
  change Measurable (fun q : ℝ × ℝ => (uncurry F q)^a - ψ a d (uncurry F q))
  exact (hm.pow_const a).sub ((psi_meas a d).comp hm)

lemma meval_at (a d μ) (hm : Measurable (uncurry F))
    {E : Type*} [MeasurableSpace E] {w : E → World} {r : E → ℝ}
    (hw : Measurable w) (hr : Measurable r) :
    Measurable (fun i => eval (state a d μ (r i) (w i)) (F (r i))) :=
  Physical.param_eval (mstate a d μ hr hw) (f := fun i => F (r i))
    (hm.comp ((hr.comp measurable_fst).prodMk measurable_snd))

lemma mloss (a d μ) (hm : Measurable (uncurry F))
    {E : Type*} [MeasurableSpace E] {w : E → World} {r : E → ℝ}
    (hw : Measurable w) (hr : Measurable r) :
    Measurable (fun i => loss a d μ F (w i) (r i)) := by
  unfold loss
  exact (mvalue a d μ hm hw hr).mul (meval_at a d μ (F := fun r => discount a d (F r))
    (discount_meas a d hm) hw hr)

lemma loss_meas (a d μ) (hm : Measurable (uncurry F)) :
    Measurable (uncurry (loss a d μ F)) := by
  unfold uncurry
  exact mloss a d μ hm measurable_fst measurable_snd

def compensated (a d : ℝ) (μ : State) (F : ℝ → ℝ → ℝ) (t : ℝ) (ω : World) :=
  value a d μ F ω t + ∫ r in Ioc 0 t, loss a d μ F ω r

lemma compensated_read (a d μ t) (hm : Measurable (uncurry F)) :
    Measurable[flow a t] (compensated a d μ F t) := by
  have hi := ((loss_meas a d μ hm).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 t))).measurable
  refine past_map ((mvalue a d μ hm measurable_id' measurable_const).add hi) ?_
  intro ω p hp
  unfold compensated
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [value,state_before a d μ t ω p hp,value]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  unfold loss value
  rw [state_before a d μ r ω p (hr.2.trans_lt hp)]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.psi_meas
#print axioms StableHeat.Cut.Laplace.loss_meas
#print axioms StableHeat.Cut.Laplace.compensated_read

