import checks.LogRate

/-! Integrals over space and the full mark measure. The common estimate
below proves integrability before interchanging the two integrations. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


abbrev Kernel := ℝ → ℝ → ℝ → ℝ
abbrev marks (a : ℝ) := (volume : Measure ℝ).prod (nu a)
def field (a : ℝ) (V f g : ℝ → ℝ) (K : Kernel) (q : ℝ × ℝ) :=
  K (bg a V g q.1) (dx a V f g q.1) q.2
def bySite (a : ℝ) (V f g : ℝ → ℝ) (K : Kernel) (y : ℝ) :=
  ∫ z, field a V f g K (y,z) ∂nu a
def full (a r : ℝ) (V f g : ℝ → ℝ) (K : Kernel) :=
  r * ∫ q, field a V f g K q ∂marks a
def regular (a : ℝ) (V f g : ℝ → ℝ) (K : Kernel) := Integrable (field a V f g K) (marks a)

variable {K : Kernel} {B : ℝ → ℝ}

lemma of_bound (hm : Measurable (field a V f g K)) (hb : Integrable B)
    (H : ∀ᵐ y ∂volume, Integrable (fun z => field a V f g K (y,z)) (nu a) ∧
      (∀ᵐ z ∂nu a, 0 ≤ field a V f g K (y,z)) ∧ bySite a V f g K y ≤ B y) :
    regular a V f g K := by
  rw [regular,marks,integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨H.mono fun _ h => h.1,hb.mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [H] with y hy
  have he : (∫ z, ‖field a V f g K (y,z)‖ ∂nu a) = bySite a V f g K y :=
    integral_congr_ae (hy.2.1.mono fun _ h => Real.norm_of_nonneg h)
  rw [he,Real.norm_of_nonneg (show 0 ≤ bySite a V f g K y from integral_nonneg_of_ae hy.2.1)]
  exact hy.2.2

lemma regular.sites (h : regular a V f g K) :
    Integrable (bySite a V f g K) := Integrable.integral_prod_left h

lemma regular.eq (h : regular a V f g K) (r) :
    full a r V f g K = r * ∫ y, bySite a V f g K y :=
  congrArg (r * ·) (integral_prod _ h)

lemma bg_nn (S : Scene f g) (hV : Data V) (a y) :
    0 ≤ bg a V g y := mul_nonneg (hV.nn _) (root_nonneg _ (S.low.nn _))

lemma bg_power (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (y) :
    (bg a V g y)^a = g y * source a V y := by
  rw [bg,base,mul_rpow (hv.nn _) (root_nonneg _ (S.low.nn _)),
    root_pow (zero_lt_one.trans ha.1) (S.low.nn _),source,mul_comm]

lemma dx_nn (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) {y : ℝ} (hy : g y ≤ f y) :
    0 ≤ dx a V f g y := offset_nn (zero_lt_one.trans ha.1) (S.low.nn y) hy (hv.nn y)

lemma mark_meas (S : Scene f g) (hv : Data V) (a) :
    Measurable (fun q : ℝ × ℝ => (bg a V g q.1,dx a V f g q.1,q.2)) := by
  have hf := S.high.meas
  have hg := S.low.meas
  have hm := hv.meas
  unfold bg dx base offset root
  fun_prop

lemma mark_field (S : Scene f g) (hv : Data V) (a)
    (hm : Measurable (fun q : ℝ × ℝ × ℝ => K q.1 q.2.1 q.2.2)) :
    Measurable (field a V f g K) := hm.comp (mark_meas S hv a)

lemma rate_eq (a D V f g) :
    bySite a V f g (density D) = rate a D V f g := by
  funext y
  simp only [bySite,field,rate,costRate]

lemma cost_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (density D) := by
  refine of_bound (mark_field S hv a ?_) (rate_int S ha hv hD) ?_
  · unfold density quadratic boost; fun_prop
  filter_upwards [S.order] with y hy
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  rw [rate_eq]
  simp only [field]
  exact ⟨density_int ha hD hn hp,(Levy.ae_pos a).mono fun _ hz =>
    (density_bound hD hn hp hz.le).1,le_rfl⟩

lemma full_cost (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (r) : full a r V f g (density D) = J a D r V f g := by
  rw [(cost_regular S ha hv hD).eq,rate_eq,J]

lemma compensated_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) :
    regular a V f g (fun v _ => compensated v) := by
  have hp := (zero_lt_one.trans ha.1).le
  refine of_bound (mark_field S hv a ?_) ((S.low.integral (power_data hv hp).toBB).const_mul
    (a-1)) ?_
  · unfold compensated; fun_prop
  filter_upwards with y
  obtain ⟨hi,he⟩ := finite_drift ha (bg_nn S hv a y)
  rw [bg_power S ha hv] at he
  refine ⟨hi,?_,he.le⟩
  filter_upwards with z
  change 0 ≤ 1-exp (-(bg a V g y*z))*(1+bg a V g y*z)
  rw [sub_nonneg,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
  exact add_one_le_exp _

lemma compensated_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (r) :
    full a r V f g (fun v _ => compensated v) = (a-1)*U a r V g := by
  rw [(compensated_regular S ha hv).eq,U,pair,mul_left_comm (a-1),← integral_const_mul (a-1)]
  refine congrArg (r * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  have he := (finite_drift ha (bg_nn S hv a y)).2
  rw [bg_power S ha hv] at he
  exact he

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.full_cost
#print axioms StableHeat.Growth.Sampling.compensated_full

