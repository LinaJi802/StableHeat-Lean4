import StableHeat.Cloud.Finite

/-! The insertion identity is proved by counting each of the n atoms of
a batch and then shifting the exponential series. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (m : Measure E) [IsFiniteMeasure m]
  {F : Bin E → E → ℝ≥0∞}

def observe (F : Bin E → E → ℝ≥0∞) (b : Bin E) := ∫⁻ x, F b x ∂(b : Measure E)
def insertCost (F : Bin E → E → ℝ≥0∞) (b : Bin E) := ∫⁻ x, F (put b x) x ∂m

lemma mobs (h : Measurable (Function.uncurry F)) : Measurable (observe F) :=
  mbin measurable_id' h

lemma mcost (h : Measurable (Function.uncurry F)) : Measurable (insertCost m F) :=
  (show Measurable (fun p : Bin E × E => F (put p.1 p.2) p.2) from
    h.comp ((mput measurable_fst measurable_snd).prodMk measurable_snd)).lintegral_prod_right'

lemma obs_put (h : Measurable (Function.uncurry F)) (b : Bin E) (x) :
    observe F (put b x) = observe (fun c => F (put c x)) b + F (put b x) x := by
  change (∫⁻ y, F (put b x) y ∂((b : Measure E) + Measure.dirac x)) = _
  rw [lintegral_add_measure,lintegral_dirac' _ (show Measurable (F (put b x)) from
    h.comp (measurable_const.prodMk measurable_id'))]
  rfl

lemma batch_step (h : Measurable (Function.uncurry F)) (n) :
    (∫⁻ b, observe F b ∂batch m (n+1)) =
      (∫⁻ x, ∫⁻ b, observe (fun c => F (put c x)) b ∂batch m n ∂m) +
        ∫⁻ b, insertCost m F b ∂batch m n := by
  have hm : Measurable (fun p : E × Bin E => F (put p.2 p.1) p.1) :=
    h.comp ((mput measurable_snd measurable_fst).prodMk measurable_fst)
  rw [expand m n (mobs h)]
  simp_rw [obs_put h]
  rw [show (∫⁻ b, insertCost m F b ∂batch m n) =
    ∫⁻ x, ∫⁻ b, F (put b x) x ∂batch m n ∂m from (lintegral_lintegral_swap hm.aemeasurable).symm,
    ← lintegral_add_right _ (show Measurable (fun x => ∫⁻ b, F (put b x) x ∂batch m n) from hm.lintegral_prod_right')]
  refine lintegral_congr fun x => ?_
  exact lintegral_add_right _ (show Measurable (fun b => F (put b x) x) from
    hm.comp (measurable_const.prodMk measurable_id'))

lemma batch_mecke (n : ℕ) (h : Measurable (Function.uncurry F)) :
    (∫⁻ b, observe F b ∂batch m (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ b, insertCost m F b ∂batch m n := by
  induction n generalizing F with
  | zero =>
    rw [batch_step m h]
    have he (x : E) : (∫⁻ b, observe (fun c => F (put c x)) b ∂batch m 0) = 0 := by
      rw [batch,lintegral_dirac' _ (mobs (F := fun c => F (put c x)) (h.comp ((mput measurable_fst measurable_const).prodMk measurable_snd)))]
      simp [observe]
    simp [he]
  | succ n ih =>
    rw [batch_step m h,expand m n (mcost m h)]
    have hh (x : E) := ih (F := fun c => F (put c x))
      (h.comp ((mput measurable_fst measurable_const).prodMk measurable_snd))
    simp_rw [hh]
    rw [lintegral_const_mul' _ _ (by finiteness),Nat.cast_succ (n+1),add_mul,one_mul]
    congr 2
    exact lintegral_congr fun x => lintegral_congr fun b => lintegral_congr fun y => by
      dsimp only; rw [put_swap]

theorem mecke (h : Measurable (Function.uncurry F)) :
    (∫⁻ b, ∫⁻ x, F b x ∂(b : Measure E) ∂law m) =
      ∫⁻ b, ∫⁻ x, F (put b x) x ∂m ∂law m := by
  change (∫⁻ b, observe F b ∂law m) = ∫⁻ b, insertCost m F b ∂law m
  rw [law,lintegral_sum_measure,lintegral_sum_measure,tsum_eq_zero_add' CompleteLattice.summable]
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [batch,lintegral_dirac' _ (mobs h),show observe F 0 = 0 by simp [observe],mul_zero,zero_add]
  exact tsum_congr fun n => by rw [batch_mecke m n h,← mul_assoc,factor_succ]

end StableHeat.Cloud
