import checks.LogMoment
import checks.GapCost

/-! The finite compensated drift and the tilted second moments at one
spatial point. The two order-one terms are never integrated separately. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def compensated (v z : ℝ) := 1-exp (-(v*z))*(1+v*z)
def cross (D v x z : ℝ) := exp (-(v*z))*boost D x z*(v*z)
def mixedMark (v c z : ℝ) := exp (-(v*z))*(c*z)*(v*z)
def pureMark (v z : ℝ) := exp (-(v*z))*(v*z)^2
def levyFirst (v c z : ℝ) := c*z*(1-exp (-(v*z)))

lemma first (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (c : ℝ) :
    Integrable (levyFirst v c) (nu a) ∧
    (∫ z, levyFirst v c z ∂nu a) = a*v^(a-1)*c := by
  have he : levyFirst v c = fun z => c * (z*(1-exp (-(v*z)))) := by
    funext z; rw [levyFirst,mul_assoc]
  rw [he,integral_const_mul,Levy.first ha hv,mul_comm c]
  exact ⟨(first_int ha hv).const_mul _,rfl⟩

lemma finite_drift (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    Integrable (compensated v) (nu a) ∧
    (∫ z, compensated v z ∂nu a) = (a-1)*v^a := by
  have he : compensated v = levyFirst v v - (fun z => κ (v*z)) := by
    funext z; rw [Pi.sub_apply,compensated,levyFirst,κ]; ring
  obtain ⟨hi,hu⟩ := first ha hv v
  rw [he]
  refine ⟨hi.sub (Ito.κ_int ha hv),?_⟩
  rw [integral_sub' hi (Ito.κ_int ha hv),hu]
  have hκ : (∫ z, κ (v*z) ∂nu a) = v^a := Levy.laplace ha hv
  rw [hκ,rpow_split ha.1 hv]
  ring

lemma mixed_exact (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (c : ℝ) :
    Integrable (mixedMark v c) (nu a) ∧
    (∫ z, mixedMark v c z ∂nu a) = (a-1)*(a*v^(a-1)*c) := by
  have hp := sub_pos.mpr ha.1
  rcases hv.eq_or_lt with he|hv
  · rw [← he,show mixedMark 0 c = fun _ => 0 by funext z; simp [mixedMark]]
    simp [zero_rpow hp.ne']
  have hi : Integrable (fun z => z^2*exp (-(v*z))) (nu a) := by
    apply Integrable.of_integral_ne_zero
    rw [Levy.tilted_second ha hv]
    have := zero_lt_one.trans ha.1
    positivity
  have he : mixedMark v c = fun z => (c*v)*(z^2*exp (-(v*z))) := by
    funext z; unfold mixedMark; ring
  rw [he,integral_const_mul,Levy.tilted_second ha hv]
  refine ⟨hi.const_mul _,?_⟩
  have he' : v^(a-2)*v = v^(a-1) := by
    rw [← Real.rpow_add_one hv.ne',show a-2+1 = a-1 by ring]
  rw [← he']
  ring

lemma pure_exact (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    Integrable (pureMark v) (nu a) ∧
    (∫ z, pureMark v z ∂nu a) = a*(a-1)*v^a := by
  rw [show pureMark v = mixedMark v v by funext z; unfold pureMark mixedMark; ring,
    (mixed_exact ha hv v).2,rpow_split ha.1 hv]
  exact ⟨(mixed_exact ha hv v).1,by ring⟩

lemma cross_bound (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    cross D v x z ∈ Icc 0 (mixedMark v (x/D) z) := by
  have hw := boost_bound hD hx hz
  exact ⟨mul_nonneg (mul_nonneg (exp_pos _).le hw.1) (mul_nonneg hv hz),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 (exp_pos _).le) (mul_nonneg hv hz)⟩

lemma cross_integral (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (cross D v x) (nu a) ∧
      (∫ z, cross D v x z ∂nu a) ∈ Icc 0 ((a-1)*(a*v^(a-1)*(x/D))) := by
  have hh := (Levy.ae_pos a).mono fun _ hz => cross_bound hD hv hx hz.le
  obtain ⟨hi,he⟩ := mixed_exact ha hv (x/D)
  have hm : Measurable (cross D v x) := by unfold cross boost; fun_prop
  have hj := hi.mono' hm.aestronglyMeasurable (hh.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  exact ⟨hj,integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    (integral_mono_ae hj hi (hh.mono fun _ h => h.2)).trans_eq he⟩

lemma damped_square (hv : 0 ≤ v) : exp (-v)*v^2 ≤ 4*(1-exp (-v)) := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ v/2+1) (add_one_le_exp (v/2)) 2
  rw [sq (exp _),← exp_add,add_halves] at h
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have he := mul_inv_cancel₀ (exp_pos v).ne'
  linarith only [h,hv,he]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.finite_drift
#print axioms StableHeat.Growth.Sampling.cross_integral

