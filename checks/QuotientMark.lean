import checks.TestDrift

/-! The mark kernel for the ratio in (4.12). The sign after subtraction
of the linear term controls the drift even when the test is unbounded. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A : ℝ → ℝ}

def penalty (b D v x z : ℝ) :=
  (x/D*z) * (1 - tilt b D v x z/(1+x/D*z))

lemma quotient_jump (hD : 0 < D) (hx : 0 ≤ x) (hz : 0 ≤ z) (u c : ℝ) :
    (D*u + x*z*c)/(D+x*z) - u = (x/D*z)*(c-u)/(1+x/D*z) := by
  have hp : 0 < 1+x/D*z := by positivity
  have hh : 0 < D+x*z := by positivity
  have he : 1+x/D*z = (D+x*z)/D := by field_simp
  rw [he]
  field_simp
  ring

lemma penalty_bound (hb : b ≤ 1) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hb₀ : 0 ≤ b) :
    penalty b D v x z ∈ Icc 0 (levyFirst v (x/D) z + quadratic (x/D*z)) := by
  have hw := boost_bound hD hx hz
  have hl := hw.1.trans hw.2
  have hp : 0 < 1+x/D*z := by positivity
  have hm := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz))
  have he := (exp_pos (-(v*z))).le
  have hu : b*boost D x z ≤ x/D*z := (mul_le_of_le_one_left hw.1 hb).trans hw.2
  have hn := mul_nonneg hb₀ hw.1
  have hh : tilt b D v x z ≤ 1+x/D*z :=
    (mul_le_of_le_one_left (by positivity) hm).trans (add_le_add le_rfl hu)
  refine ⟨mul_nonneg hl (sub_nonneg.mpr ((div_le_one hp).mpr hh)),?_⟩
  have h₁ : exp (-(v*z)) * (x/D*z - b*boost D x z) ≤ x/D*z :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hu) hm).trans (sub_le_self _ hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hl
  rw [penalty,levyFirst,quadratic,tilt]
  generalize x/D*z = t at hp h₂ ⊢
  generalize exp (-(v*z)) = e at h₂ ⊢
  field_simp
  linarith only [h₂]

lemma quadConstant_nn (a) : 0 ≤ quadConstant a :=
  integral_nonneg_of_ae ((Levy.ae_pos a).mono fun _ hz => quad_nn hz.le)

lemma penalty_int (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (penalty b D v x) (nu a) ∧
      (∫ z, penalty b D v x z ∂nu a) ∈ Icc 0 (a*v^(a-1)*(x/D) + (x/D)^a*quadConstant a) := by
  obtain ⟨hi,he⟩ := first ha hv (x/D)
  obtain ⟨hj,hf⟩ := quad_scaled ha (div_nonneg hx hD.le)
  have hm : Measurable (penalty b D v x) := by unfold penalty tilt boost; fun_prop
  have hh := (Levy.ae_pos a).mono fun _ hz => penalty_bound hb.2 hD hv hx hz.le hb.1
  have hp := (hi.add hj).mono' hm.aestronglyMeasurable (hh.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨hp,integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    (integral_mono_ae hp (hi.add hj) (hh.mono fun _ h => h.2)).trans_eq ?_⟩
  rw [integral_add' hi hj,he,hf]

def ceiling (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) :=
  psi a D V f g y + star a D V f g y*quadConstant a

lemma penalty_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (penalty b D) y ∈ Icc 0 (ceiling a D V f g y) := by
  filter_upwards [S.order] with y hy
  simp only [bySite,field]
  have hh := (penalty_int ha hb hD (bg_nn S hv a y) (dx_nn S ha hv hy)).2
  exact ⟨hh.1,hh.2.trans (add_le_add (mixed ha.1 (S.low.nn y) hy (hv.nn y) hD) le_rfl)⟩

lemma penalty_weighted (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => V y*A y)) :
    Integrable (scaledField a V f g A (penalty b D)) (marks a) := by
  refine weighted_int (B := ceiling a D V f g) (mark_field S hv a ?_) hA hAn ?_ ?_
  · unfold penalty tilt boost; fun_prop
  · refine ((weighted_psi S ha hv hVA D).add
      ((weighted_star S ha hv hD hA hAn hVA).mul_const (quadConstant a))).congr ?_
    refine ae_of_all _ fun y => ?_
    simp only [Pi.add_apply,ceiling,mul_add,mul_assoc]
  filter_upwards [S.order,penalty_ae S ha hb hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field]; exact (penalty_int ha hb hD hn hp).1
  exact (Levy.ae_pos a).mono fun _ hz => (penalty_bound hb.2 hD hn hp hz.le hb.1).1

lemma penalty_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (penalty b D) := by
  have hi := penalty_weighted S ha hb hv hD (measurable_const (a := (1:ℝ)))
    (fun _ => zero_le_one) (by simpa only [mul_one] using hv)
  exact hi.congr (ae_of_all _ fun q => one_mul _)

lemma penalty_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (hD : 0 < D) (x) :
    let V := infiniteTest a r x
    full a r V f g (penalty b D) ≤ PiD D V f g (potential a r x) +
      Istar a D r V f g * quadConstant a := by
  have hv := infinite_data ha hr x
  have hi := penalty_regular S ha hb hv hD
  have hj := psi_int S ha hv D
  have hk := (star_int S ha hv hD).mul_const (quadConstant a)
  have ht := integral_mono_ae hi.sites (hj.add hk)
    ((penalty_ae S ha hb hv hD).mono fun _ h => h.2)
  rw [integral_add' hj hk,integral_mul_const] at ht
  dsimp only
  rw [hi.eq,← pi_eq ha hr,Istar]
  exact (mul_le_mul_of_nonneg_left ht hr.le).trans_eq (by ring)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.quotient_jump
#print axioms StableHeat.Growth.Sampling.penalty_full

