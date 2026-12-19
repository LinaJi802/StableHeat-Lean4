import checks.SpaceMarks

/-! Product-integrable terms of the log drift in (4.10). -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma cross_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (cross D) y ∈ Icc 0 ((a-1)*psi a D V f g y) := by
  filter_upwards [S.order] with y hy
  have he := (cross_integral ha hD (bg_nn S hv a y) (dx_nn S ha hv hy)).2
  simp only [bySite,field]
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left
    (mixed ha.1 (S.low.nn y) hy (hv.nn y) hD) (sub_nonneg.mpr ha.1.le))⟩

lemma cross_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (cross D) := by
  refine of_bound (mark_field S hv a ?_) ((psi_int S ha hv D).const_mul (a-1)) ?_
  · unfold cross boost; fun_prop
  filter_upwards [S.order,cross_ae S ha hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field]; exact (cross_integral ha hD hn hp).1
  exact (Levy.ae_pos a).mono fun _ hz => (cross_bound hD hn hp hz.le).1

lemma cross_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    full a r (infiniteTest a r x) f g (cross D) ∈ Icc 0 1 := by
  have hv := infinite_data ha hr x
  have hi := cross_regular S ha hv hD
  have hb := cross_ae S ha hv hD
  rw [hi.eq]
  refine ⟨mul_nonneg hr.le (integral_nonneg_of_ae (hb.mono fun _ hy => hy.1)),?_⟩
  have hh := integral_mono_ae hi.sites ((psi_int S ha hv D).const_mul (a-1))
    (hb.mono fun _ hy => hy.2)
  refine (mul_le_mul_of_nonneg_left hh hr.le).trans ?_
  rw [integral_const_mul,mul_left_comm r,pi_eq ha hr]
  exact (mul_le_mul_of_nonneg_left (pi_bound S ha hr he hD).2
    (sub_nonneg.mpr ha.1.le)).trans_eq ((mul_comm _ _).trans (p_mul ha.1))

lemma remainder_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (remainder b D) y ∈
      Icc (7/18 * rate a D V f g y) (star a D V f g y * logConstant a) := by
  filter_upwards [S.order] with y hy
  simp only [bySite,field,rate,star]
  exact (remainder_integral ha hb hD (bg_nn S hv a y) (dx_nn S ha hv hy)).2

lemma remainder_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (remainder b D) := by
  refine of_bound (mark_field S hv a ?_) ((star_int S ha hv hD).mul_const (logConstant a)) ?_
  · unfold remainder residual boost; fun_prop
  filter_upwards [S.order,remainder_ae S ha hb hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field]; exact (remainder_integral ha hb hD hn hp).1
  filter_upwards [Levy.ae_pos a] with z hz
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 7/18) (density_bound hD hn hp hz.le).1).trans
    (remainder_bounds hb hD hn hp hz.le).1

lemma remainder_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    7/18 * J a D r V f g ≤ full a r V f g (remainder b D) := by
  have hi := remainder_regular S ha hb hv hD
  rw [hi.eq,J,mul_left_comm (7/18:ℝ),← integral_const_mul (7/18:ℝ)]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae ((rate_int S ha hv hD).const_mul _)
    hi.sites ((remainder_ae S ha hb hv hD).mono fun _ hy => hy.1)) hr

lemma drift_total (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) (r) :
    regular a V f g (drift b D) ∧ full a r V f g (drift b D) =
      (a-1)*U a r V g - b * full a r V f g (cross D) + full a r V f g (remainder b D) := by
  have hi := compensated_regular S ha hv
  have hj := cross_regular S ha hv hD
  have hk := remainder_regular S ha hb hv hD
  have he : field a V f g (drift b D) = field a V f g (fun v _ => compensated v) -
      (fun q => b * field a V f g (cross D) q) + field a V f g (remainder b D) := by
    funext q
    simp only [field,split_drift,Pi.add_apply,Pi.sub_apply]
  rw [← compensated_full S ha hv r,regular,full,full,full,full,he]
  unfold regular at hi hj hk
  refine ⟨(hi.sub (hj.const_mul b)).add hk,?_⟩
  rw [integral_add' (hi.sub (hj.const_mul b)) hk,integral_sub' hi (hj.const_mul b),
    integral_const_mul]
  ring

/-- The equality and the two lower bounds of (4.10). The restriction
D ≤ 1 is not needed for the drift. -/
theorem glog (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hb : b ∈ Icc (8/9:ℝ) 1) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    regular a V f g (drift b D) ∧
    full a r V f g (drift b D) = U a r V g / p a -
      b * full a r V f g (cross D) + full a r V f g (remainder b D) ∧
    U a r V g / p a - 1 + 7/18 * J a D r V f g ≤ full a r V f g (drift b D) ∧
    -1 + 7/18 * (U a r V g + J a D r V f g) ≤ U a r V g / p a - 1 + 7/18 * J a D r V f g := by
  have hv := infinite_data ha hr x
  obtain ⟨hi,h⟩ := drift_total S ha hb hv hD r
  have hn := mul_nonneg hr.le (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  have hu : 0 ≤ U a r (infiniteTest a r x) g := hn
  have hq : 7/18 ≤ a-1 := by
    rw [p,div_lt_iff₀ (sub_pos.mpr ha.1)] at hp
    linarith
  have hh := cross_full S ha hr he hD
  have ht := (mul_le_of_le_one_left hh.1 hb.2).trans hh.2
  have hl := remainder_full S ha hb hv hD hr.le
  refine ⟨hi,?_⟩
  dsimp only [p]
  rw [one_div (a-1),div_inv_eq_mul,h]
  refine ⟨by ring,?_,?_⟩
  · linarith only [ht,hl]
  · linarith only [mul_le_mul_of_nonneg_right hq hu]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.glog

