import checks.WeightedMark

/-! Compensator part of (4.11). A is the test ratio φ/F at the moving
spatial coordinate. It is allowed to be unbounded. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A : ℝ → ℝ}

def bgFirst (v _x z : ℝ) := levyFirst v v z
def bgChange (b D v x z : ℝ) := (tilt b D v x z - 1)*(v*z)

lemma first_sites (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (y) :
    bySite a V f g bgFirst y = a * (g y * source a V y) := by
  simp only [bySite,field,bgFirst]
  rw [(first ha (bg_nn S hv a y) _).2,mul_assoc,← rpow_split ha.1 (bg_nn S hv a y),bg_power S ha hv]

lemma first_weighted (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y) (hVA : Data (fun y => V y*A y)) :
    Integrable (scaledField a V f g A bgFirst) (marks a) := by
  refine weighted_int (B := fun y => a*(g y * source a V y))
    (mark_field S hv a ?_) hA hAn ?_ ?_
  · unfold bgFirst levyFirst; fun_prop
  · have hl := prod_data (power_data hv (sub_nonneg.mpr ha.1.le)) hVA
    refine ((S.low.integral hl.toBB).const_mul a).congr (ae_of_all _ fun y => ?_)
    dsimp only [source]
    rw [rpow_split ha.1 (hv.nn y)]
    ring
  filter_upwards with y
  have hn := bg_nn S hv a y
  refine ⟨?_,?_,(first_sites S ha hv y).le⟩
  · simp only [field,bgFirst]; exact (first ha hn _).1
  filter_upwards [Levy.ae_pos a] with z hz
  exact mul_nonneg (mul_nonneg hn hz.le) (jump_small (mul_nonneg hn hz.le)).1

lemma first_weighted_eq (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y) (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    weighted a r (infiniteTest a r x) f g A bgFirst =
      a * pair g (fun y => potential a r x y*(infiniteTest a r x y*A y)) := by
  have hv := infinite_data ha hr x
  rw [weighted_eq (first_weighted S ha hv hA hAn hVA),pair,
    ← integral_const_mul r,← integral_const_mul a]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [first_sites S ha hv,source,rpow_split ha.1 (hv.nn y),← scaled ha hr]
  ring

lemma weighted_pi_eq (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x D f g) (A : ℝ → ℝ) :
    r * (∫ y, A y * psi a D (infiniteTest a r x) f g y) =
      PiD D (infiniteTest a r x) f g (fun y => potential a r x y * A y) := by
  rw [PiD,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [← scaled ha hr,psi,excess,excess,source,
    rpow_split ha.1 ((infinite_data ha hr x).nn y)]
  ring

lemma cross_weighted_le (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    weighted a r (infiniteTest a r x) f g A (cross D) ∈
      Icc 0 ((a-1) * PiD D (infiniteTest a r x) f g (fun y => potential a r x y*A y)) := by
  have hv := infinite_data ha hr x
  have hi := weighted_cross S ha hv hD hA hAn hVA
  have he := cross_ae S ha hv hD
  rw [weighted_eq hi,← weighted_pi_eq ha hr,mul_left_comm (a-1),← integral_const_mul (a-1)]
  refine ⟨mul_nonneg hr.le (integral_nonneg_of_ae
    (he.mono fun y hy => mul_nonneg (hAn y) hy.1)),mul_le_mul_of_nonneg_left
      (integral_mono_ae (weighted_integral hi) ((weighted_psi S ha hv hVA D).const_mul _) ?_) hr.le⟩
  filter_upwards [he] with y hy
  rw [mul_left_comm (a-1)]
  exact mul_le_mul_of_nonneg_left hy.2 (hAn y)

theorem background_change (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hb : b ≤ 1) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    let q := potential a r x
    Integrable (scaledField a V f g A (bgChange b D)) (marks a) ∧
      weighted a r V f g A (bgChange b D) ≤
        -(a * pair g (fun y => q y*(V y*A y))) + (a-1)*PiD D V f g (fun y => q y*A y) := by
  let V := infiniteTest a r x
  have hv := infinite_data ha hr x
  have hf := first_weighted S ha hv hA hAn hVA
  have hi := weighted_cross S ha hv hD hA hAn hVA
  have eq : scaledField a V f g A (bgChange b D) = -scaledField a V f g A bgFirst +
      (fun u => b * scaledField a V f g A (cross D) u) := by
    funext u
    simp only [Pi.add_apply,Pi.neg_apply,scaledField,field,bgChange,bgFirst,tilt,levyFirst,cross]
    ring
  refine ⟨eq.symm ▸ hf.neg.add (hi.const_mul b),?_⟩
  have hc := cross_weighted_le S ha hr hD hA hAn hVA
  have hd := (mul_le_of_le_one_left hc.1 hb).trans hc.2
  have he := first_weighted_eq S ha hr hA hAn hVA
  have hk : weighted a r V f g A (bgChange b D) = -weighted a r V f g A bgFirst +
      b * weighted a r V f g A (cross D) := by
    unfold weighted
    rw [eq,integral_add' hf.neg (hi.const_mul b),integral_neg',integral_const_mul]
    ring
  rw [he] at hk
  exact hk.le.trans (add_le_add le_rfl hd)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.background_change

