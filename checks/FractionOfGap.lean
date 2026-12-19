import checks.SpatialGenerator
import checks.BackgroundDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def ry (a x y : ℝ) :=
  if y < x then (a * y^(1-1/a) * (x^(1/a)-y^(1/a))) / (x-y) else 1
def portion (a : ℝ) (f g : ℝ → ℝ) (y : ℝ) := ry a (f y) (g y)
def linearCost (D : ℝ) : Kernel := fun v x => levyFirst v (x/D)

theorem ry_range (ha : 1 < a) (hy : 0 ≤ y) (hx : y ≤ x) :
    ry a x y ∈ Icc 0 1 ∧
    (x-y)*ry a x y = a * (root a y)^(a-1) * (root a x - root a y) := by
  have hp := zero_lt_one.trans ha
  have he : (root a y)^(a-1) = y^(1-1/a) := by
    rw [root,← Real.rpow_mul hy,show 1/a*(a-1)=1-1/a by field_simp]
  have ht := root_tangent ha hy hx
  have hn := mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg
    (root_nonneg a hy) (a-1))) (sub_nonneg.mpr (root_order hp hy hx))
  rcases hx.eq_or_lt with rfl|hl
  · simp [ry]
  have hh : 0 < x-y := sub_pos.mpr hl
  unfold ry
  rw [ite_eq_left hl,← he]
  exact ⟨⟨div_nonneg hn hh.le,(div_le_one hh).mpr ht⟩,mul_div_cancel₀ _ hh.ne'⟩

lemma linear_sites (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (D)
    {y : ℝ} (hy : g y ≤ f y) :
    bySite a V f g (linearCost D) y = portion a f g y * psi a D V f g y := by
  have hp := (ry_range ha.1 (S.low.nn y) hy).2
  simp only [bySite,field,linearCost]
  rw [(first ha (bg_nn S hv a y) _).2,bg,base,dx,offset,
    mul_rpow (hv.nn y) (root_nonneg _ (S.low.nn y)),psi,excess,source,rpow_split ha.1 (hv.nn y)]
  unfold portion
  linear_combination -(V y)^(a-1)*V y/D * hp

lemma linear_weighted (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => V y*A y)) :
    Integrable (scaledField a V f g A (linearCost D)) (marks a) := by
  refine weighted_int (B := psi a D V f g) (mark_field S hv a ?_) hA hAn
    (weighted_psi S ha hv hVA D) ?_
  · unfold linearCost levyFirst; fun_prop
  filter_upwards [S.order] with y hy
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,?_⟩
  · simp only [field,linearCost]
    exact (first ha hn (dx a V f g y/D)).1
  · filter_upwards [Levy.ae_pos a] with z hz
    simp only [field,linearCost,levyFirst]
    exact mul_nonneg (by positivity) (jump_small (mul_nonneg hn hz.le)).1
  simp only [bySite,field,linearCost]
  rw [(first ha hn _).2]
  exact mixed ha.1 (S.low.nn y) hy (hv.nn y) hD

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ry_range
#print axioms StableHeat.Growth.Sampling.linear_sites
#print axioms StableHeat.Growth.Sampling.linear_weighted

