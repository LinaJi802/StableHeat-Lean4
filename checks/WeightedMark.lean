import checks.SpatialDrift

/-! Allow a spatial weight which need not be bounded by itself. Only the
weighted test V R needs to be bounded in the applications. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {K : Kernel} {A B E : ℝ → ℝ}

def scaledField (a : ℝ) (V f g A : ℝ → ℝ) (K : Kernel) (q : ℝ × ℝ) :=
  A q.1 * field a V f g K q
def weighted (a r : ℝ) (V f g A : ℝ → ℝ) (K : Kernel) :=
  r * ∫ q, scaledField a V f g A K q ∂marks a

lemma prod_data (hv : Data V) (hw : Data W) : Data (fun y => V y*W y) := by
  obtain ⟨C,hc⟩ := hv.bound
  obtain ⟨B,hb⟩ := hw.bound
  refine ⟨⟨hv.meas.mul hw.meas,C*B,fun y => ?_⟩,fun y => mul_nonneg (hv.nn _) (hw.nn _)⟩
  rw [abs_mul]
  exact mul_le_mul (hc _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hc 0))

lemma weighted_eq (hi : Integrable (scaledField a V f g A K) (marks a)) (r) :
    weighted a r V f g A K = r * ∫ y, A y * bySite a V f g K y := by
  rw [weighted,marks,integral_prod _ hi]
  refine congrArg (r * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only [bySite,scaledField]
  rw [integral_const_mul]

lemma weighted_integral (hi : Integrable (scaledField a V f g A K) (marks a)) :
    Integrable (fun y => A y * bySite a V f g K y) := by
  refine hi.integral_prod_left.congr (ae_of_all _ fun y => ?_)
  dsimp only [bySite,scaledField]
  rw [integral_const_mul]

lemma weighted_int (hm : Measurable (field a V f g K)) (hA : Measurable A)
    (hAn : ∀ y, 0 ≤ A y) (hB : Integrable (fun y => A y * B y))
    (H : ∀ᵐ y ∂volume, Integrable (fun z => field a V f g K (y,z)) (nu a) ∧
      (∀ᵐ z ∂nu a, 0 ≤ field a V f g K (y,z)) ∧ bySite a V f g K y ≤ B y) :
    Integrable (scaledField a V f g A K) (marks a) := by
  have hf : Measurable (scaledField a V f g A K) := (hA.comp measurable_fst).mul hm
  rw [marks,integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨H.mono fun y h => h.1.const_mul (A y),
    hB.mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [H] with y hy
  have he : (∫ z, ‖scaledField a V f g A K (y,z)‖ ∂nu a) = A y * bySite a V f g K y := by
    rw [bySite,← integral_const_mul]
    exact integral_congr_ae (hy.2.1.mono fun _ h => Real.norm_of_nonneg (mul_nonneg (hAn y) h))
  have hp : 0 ≤ bySite a V f g K y := integral_nonneg_of_ae hy.2.1
  rw [he,Real.norm_of_nonneg (mul_nonneg (hAn y) hp)]
  exact mul_le_mul_of_nonneg_left hy.2.2 (hAn y)

lemma weighted_psi (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hVA : Data (fun y => V y*A y)) (D) :
    Integrable (fun y => A y * psi a D V f g y) := by
  have h₁ := power_data hv (sub_nonneg.mpr ha.1.le)
  have hi := (excess_int S (prod_data h₁ hVA)).1.div_const D
  refine hi.congr (ae_of_all _ fun y => ?_)
  dsimp only [psi,excess,source]
  rw [rpow_split ha.1 (hv.nn y)]
  ring

lemma weighted_star (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => V y*A y)) :
    Integrable (fun y => A y * star a D V f g y) := by
  have hi := weighted_psi S ha hv hVA (D^a)
  refine hi.mono' (hA.aestronglyMeasurable.mul (star_int S ha hv hD).aestronglyMeasurable) ?_
  filter_upwards [S.order] with y hy
  have hp := dx_nn S ha hv hy
  have hn : 0 ≤ star a D V f g y := rpow_nonneg (div_nonneg hp hD.le) a
  rw [Real.norm_of_nonneg (mul_nonneg (hAn y) hn)]
  refine mul_le_mul_of_nonneg_left ?_ (hAn y)
  rw [star,div_rpow hp hD.le]
  exact div_le_div_of_nonneg_right (dx_bound ha.1 (S.low.nn y) hy (hv.nn y)) (rpow_nonneg hD.le _)

lemma weighted_cross (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => V y*A y)) :
    Integrable (scaledField a V f g A (cross D)) (marks a) := by
  refine weighted_int (B := fun y => (a-1)*psi a D V f g y) (mark_field S hv a ?_)
    hA hAn ?_ ?_
  · unfold cross boost; fun_prop
  · exact ((weighted_psi S ha hv hVA D).const_mul (a-1)).congr
      (ae_of_all _ fun y => mul_left_comm _ _ _)
  filter_upwards [S.order,cross_ae S ha hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field]; exact (cross_integral ha hD hn hp).1
  exact (Levy.ae_pos a).mono fun _ hz => (cross_bound hD hn hp hz.le).1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.weighted_cross
#print axioms StableHeat.Growth.Sampling.weighted_star

