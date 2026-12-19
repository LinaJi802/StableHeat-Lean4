import checks.MixedMajorant

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem major_integral (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    Integrable (mixedSpace a V f g) ∧
    (∫ q, field a V f g (mixedCap D) q ∂dI a r) =
      a*r/(p a*D) * ∫ y, mixedSpace a V f g y := by
  have hi := major_regular S ha hv hD
  have hh : bySite a V f g (mixedCap D) = fun y => a*(a-1)/D * mixedSpace a V f g y := by
    funext y
    exact major_point ha (hv.nn y) (S.low.nn y) (f y) D
  constructor
  · have hp : 0 < a := zero_lt_one.trans ha.1
    have h₁ : 0 < a-1 := sub_pos.mpr ha.1
    have he := hi.sites
    rw [hh] at he
    have hm := he.const_mul (a*(a-1)/D)⁻¹
    simp_rw [inv_mul_cancel_left₀ (by positivity : a*(a-1)/D ≠ 0)] at hm
    exact hm
  rw [full_integral hr,hi.eq,hh,integral_const_mul,p]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_one]
  ring

theorem cross_chain (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let H := infiniteTest a r x
    let P := PiD D H f g (potential a r x)
    let I := ∫ q, field a H f g (mixedCap D) q ∂dI a r
    (∫ q, field a H f g (cross D) q ∂dI a r) ≤ I ∧
    I = a*r/(p a*D) * (∫ y, mixedSpace a H f g y) ∧
    I ≤ (p a)⁻¹ * P ∧ (p a)⁻¹ * P ≤ 1 := by
  have hv := infinite_data ha hr x
  have hc := cross_regular S ha hv hD
  have hi := major_regular S ha hv hD
  have hb := major_ae S ha hv hD
  have hp : (p a)⁻¹ = a-1 := by simp [p]
  dsimp only
  refine ⟨?_,(major_integral S ha hv hD hr.le).2,?_,?_⟩
  · rw [full_integral hr.le, full_integral hr.le,hc.eq,hi.eq]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hc.sites hi.sites
      (hb.mono fun _ h => h.1)) hr.le
  · rw [full_integral hr.le,hi.eq,hp]
    have hh := integral_mono_ae hi.sites ((psi_int S ha hv D).const_mul (a-1))
      (hb.mono fun _ h => h.2)
    refine (mul_le_mul_of_nonneg_left hh hr.le).trans_eq ?_
    rw [integral_const_mul,mul_left_comm r,pi_eq ha hr]
  rw [hp]
  exact (mul_le_mul_of_nonneg_left (pi_bound S ha hr he hD).2
    (sub_nonneg.mpr ha.1.le)).trans_eq ((mul_comm _ _).trans (p_mul ha.1))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.major_integral
#print axioms StableHeat.Growth.Sampling.cross_chain

