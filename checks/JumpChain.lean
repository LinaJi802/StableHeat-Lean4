import checks.JumpFactor

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

/-- Chain rule for a finite jump path, with the terminal time included. No
regularity of the input beyond an integrable continuous-part slope is needed. -/
theorem chain (S : Finset Mark) (z : Mark → ℝ) {Y R : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : InjOn Prod.fst (S : Set Mark)) (ht : ∀ p ∈ S, p.1 ∈ Ioc 0 T)
    (hi : IntegrableOn R (Ioc 0 T))
    (h : ∀ t ∈ Icc 0 T, Y t - Y 0 = (∫ r in Ioc 0 t, R r) + jumps S z t) :
    IntegrableOn (fun r => exp (-Y r) * R r) (Ioc 0 T) ∧
    exp (-Y T) - exp (-Y 0) + (∫ r in Ioc 0 T, exp (-Y r) * R r) =
      ∑ p ∈ S, exp (-Y p.1) * (1 - exp (z p)) := by
  let E := factor (Y 0) R
  let w := changeAt S z
  let A (p : Mark) := (Ici p.1).indicator (fun r => E r * R r * w p)
  have eq : ∀ t ∈ Icc 0 T, exp (-Y t) = E t * exp (-jumps S z t) := by
    intro t hx
    unfold E factor
    rw [intervalIntegral.integral_of_le hx.1, ← exp_add]
    congr 1
    linarith only [h t hx]
  have dec : (fun r => exp (-Y r) * R r) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun r => E r * R r + ∑ p ∈ S, A p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [eq r (Ioc_subset_Icc_self hr),telescope S z r hu,mul_add,mul_one,
      add_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ≤ r
    · rw [ite_eq_left hp,show A p r = _ from indicator_of_mem
        (show r ∈ Ici p.1 from hp) (fun s => E s * R s * w p)]
      dsimp [w]
      ring
    · rw [ite_eq_right hp, show A p r = 0 from indicator_of_notMem hp _,mul_zero,zero_mul]
  have hj : ∀ p ∈ S, IntegrableOn (A p) (Ioc 0 T) ∧
      (∫ r in Ioc 0 T, A p r) = (E p.1 - E T) * w p := by
    intro p hp
    have hr : (volume.restrict (Ioc 0 T)).restrict (Ici p.1) =
        volume.restrict (Ioc p.1 T) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,Measure.restrict_restrict measurableSet_Ioi,
        inter_comm,Ioc_inter_Ioi,max_eq_right (ht p hp).1.le]
    have hc := factor_int (Y 0) (Ioc_subset_Icc_self (ht p hp)) hi
    dsimp only [A]
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
      integral_indicator measurableSet_Ici,hr,integral_mul_const]
    exact ⟨hc.1.mul_const _,congrArg (· * w p) hc.2⟩
  have hm := factor_int (Y 0) (left_mem_Icc.mpr hT) hi
  have hj' : ∀ p ∈ S, Integrable (A p) (volume.restrict (Ioc 0 T)) := fun p hp => (hj p hp).1
  refine ⟨(hm.1.add (integrable_finsetSum _ hj')).congr dec.symm,?_⟩
  have ht' : (∑ p ∈ S, if p.1 ≤ T then changeAt S z p else 0) = ∑ p ∈ S, w p :=
    Finset.sum_congr rfl fun p hp => ite_eq_left (ht p hp).2
  have h0 : (∫ t in Ioc 0 T, E t * R t) = exp (-Y 0) - E T := by
    simpa [E,factor] using hm.2
  rw [integral_congr_ae dec, integral_add hm.1 (integrable_finsetSum _ hj'),
    integral_finsetSum _ hj',h0, eq T (right_mem_Icc.mpr hT),telescope _ _ _ hu,ht']
  calc
    _ = ∑ p ∈ S, (E T * w p + ∫ r in Ioc 0 T, A p r) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hj p hp).2,eq _ (Ioc_subset_Icc_self (ht p hp))]
      dsimp only [w,changeAt]
      ring

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.chain

