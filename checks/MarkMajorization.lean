import checks.MixedExact

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def vSquare (D v x z : ℝ) := exp (-(v*z))*(1+x/D*z)*(v*z)^2
def wSquare (D v x z : ℝ) := exp (-(v*z))*logSquare (boost D x z)

lemma dominated_sites {B : ℝ → ℝ} {K : Kernel}
    (hr : 0 ≤ r) (hm : Measurable (field a V f g K)) (hb : Integrable B)
    (H : ∀ᵐ y ∂volume, Integrable (fun z => field a V f g K (y,z)) (nu a) ∧
      (∀ᵐ z ∂nu a, 0 ≤ field a V f g K (y,z)) ∧ bySite a V f g K y ≤ B y) :
    regular a V f g K ∧
      (∫ q, field a V f g K q ∂dI a r) ≤ r * ∫ y, B y := by
  have hi := of_bound hm hb H
  refine ⟨hi,?_⟩
  rw [full_integral hr,hi.eq]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hi.sites hb
    (H.mono fun _ h => h.2.2)) hr

lemma v_square_local (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (vSquare D v x) (nu a) ∧
    (∫ z, vSquare D v x z ∂nu a) ≤ a*(a-1)*v^a + 4*(a*v^(a-1)*(x/D)) := by
  have hb : ∀ᵐ z ∂nu a, vSquare D v x z ∈ Icc 0
      (pureMark v z+4*levyFirst v (x/D) z) := by
    filter_upwards [Levy.ae_pos a] with z hz
    unfold vSquare pureMark levyFirst
    have hq := mul_le_mul_of_nonneg_left (damped_square (mul_nonneg hv hz.le))
      (by positivity : 0 ≤ x/D*z)
    exact ⟨by positivity, by linarith only [hq]⟩
  have hm : Measurable (vSquare D v x) := by unfold vSquare; fun_prop
  obtain ⟨hi,he⟩ := pure_exact ha hv
  obtain ⟨hj,hj'⟩ := first ha hv (x/D)
  have hu := hi.add (hj.const_mul 4)
  have hk := hu.mono' hm.aestronglyMeasurable (hb.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨hk,(integral_mono_ae hk hu (hb.mono fun _ h => h.2)).trans_eq ?_⟩
  rw [integral_add' hi (hj.const_mul _),integral_const_mul,he,hj']

lemma w_square_local (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (wSquare D v x) (nu a) ∧
    (∫ z, wSquare D v x z ∂nu a) ≤ (x/D)^a*logConstant a := by
  have hb : ∀ᵐ z ∂nu a, wSquare D v x z ∈ Icc 0 (logSquare (x/D*z)) := by
    filter_upwards [Levy.ae_pos a] with z hz
    obtain ⟨hw,hc⟩ := boost_bound hD hx hz.le
    exact ⟨mul_nonneg (exp_pos _).le (logSquare_nn hw),
      (mul_le_of_le_one_left (logSquare_nn hw)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz.le)))).trans
          (logSquare_mono hw hc)⟩
  have hm : Measurable (wSquare D v x) := by unfold wSquare boost logSquare; fun_prop
  obtain ⟨hi,he⟩ := log_scaled ha (div_nonneg hx hD.le)
  have hk := hi.mono' hm.aestronglyMeasurable (hb.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  exact ⟨hk,(integral_mono_ae hk hi (hb.mono fun _ h => h.2)).trans_eq he⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.dominated_sites
#print axioms StableHeat.Growth.Sampling.v_square_local
#print axioms StableHeat.Growth.Sampling.w_square_local

