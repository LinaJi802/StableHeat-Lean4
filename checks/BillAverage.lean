import checks.WindowBills

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q Q' : Windows Ω}
  {u M B K : ℝ}

theorem average_bill [IsProbabilityMeasure P]
    (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hc : 0 < C) (hb : 1 < b)
    (hl : 0 < l) (hL : 0 ≤ L)
    (hm : AEMeasurable (Q.bill l) P)
    (hi : AEMeasurable (Function.uncurry (Q.lossAt a C b l L)) (P.prod (days l L)))
    (hh : ∀ᵐ w ∂P, IntegrableOn (Q.J w) (Ioc (l/2) (Q.T w)) ∧
      (∀ᵐ v ∂volume.restrict (Ioc (l/2) (Q.T w)), 0 ≤ Q.J w v) ∧ Q.bill l w ≤ 20*l) :
    let E := (l*price a b)⁻¹ * (∫ t in Ioc 0 L, survival a C b t) *
      (∫ w, Q.bill l w ∂P)
    Integrable (Q.bill l) P ∧
    bracketMean P (Q.lossAt a C b l L) l L ≤ E ∧
    E ≤ (20*timeCap a C)*b^(-(8/9:ℝ))/price a b := by
  have hn : 0 ≤ᵐ[P] Q.bill l := by
    filter_upwards [hh] with w hw
    exact integral_nonneg_of_ae (hw.2.1.mono fun _ hv => add_nonneg zero_le_one hv)
  have hk := (integrable_const (μ := P) (20*l)).mono' hm.aestronglyMeasurable
    ((hh.and hn).mono fun _ h => (Real.norm_of_nonneg h.2).le.trans h.1.2.2)
  have hu := integral_mono_ae hk (integrable_const (20*l)) (hh.mono fun _ h => h.2.2)
  rw [integral_const,probReal_univ,one_smul] at hu
  have hB : Budget P (Q.bill l) (∫ w, Q.bill l w ∂P) := ⟨hn,hk,le_rfl⟩
  have ht := price_pos hb a
  have hs : 0 ≤ ∫ t in Ioc 0 L, survival a C b t := integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨hx,hy⟩ := joint_int hi (hB.scale (div_nonneg hs ht.le))
    (hh.mono fun _ h => loss_by_bill ha hc hb h.1 h.2.1 L)
  rw [integral_prod_symm _ hx] at hy
  refine ⟨hk,(div_le_div_of_nonneg_right hy hl.le).trans_eq ?_,?_⟩
  · simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have ht' := (survival_upper ha hp hc (zero_lt_one.trans hb) hL).2
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ (l*price a b)⁻¹ by positivity)) (by positivity : 0 ≤ 20*l)).trans_eq ?_
  field_simp

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.average_bill

