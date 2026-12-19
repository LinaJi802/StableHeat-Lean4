import checks.RelativeSites
import checks.FractionOfGap

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def linearSurcharge (a D : ℝ) (V W f g : ℝ → ℝ) (q : ℝ × ℝ) :=
  (dx a V f g q.1 / D) * diffExp (bg a V g q.1) (bg a W g q.1) q.2

def differenceWeight (a : ℝ) (V W f g : ℝ → ℝ) (y : ℝ) :=
  portion a f g y * ((W y)^(a-1)-(V y)^(a-1))

theorem linear_surcharge_site (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hw : Data W) {y : ℝ} (hy : g y ≤ f y) (D) :
    Integrable (fun z => linearSurcharge a D V W f g (y,z)) (nu a) ∧
    (∫ z, linearSurcharge a D V W f g (y,z) ∂nu a) =
      excess V f g y * differenceWeight a V W f g y / D := by
  obtain ⟨hi,he⟩ := diff_int ha (bg_nn S hv a y) (bg_nn S hw a y)
  have hn := root_nonneg a (S.low.nn y)
  have hp := (ry_range ha.1 (S.low.nn y) hy).2
  simp only [linearSurcharge]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,bg,bg,base,base,
    mul_rpow (hw.nn y) hn,mul_rpow (hv.nn y) hn]
  unfold dx offset excess differenceWeight portion
  linear_combination -(V y * ((W y)^(a-1)-(V y)^(a-1))/D) * hp

theorem difference_range (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (h : ∀ y, V y ≤ W y)
    (hc : ∀ y, W y ^ (a-1) - V y ^ (a-1) ≤ C) :
    ∀ᵐ y ∂volume, differenceWeight a V W f g y ∈ Icc 0 C := by
  filter_upwards [S.order] with y hy
  have hp := (ry_range ha.1 (S.low.nn y) hy).1
  have hn := sub_nonneg.mpr (rpow_le_rpow (hv.nn y) (h y) (sub_nonneg.mpr ha.1.le))
  exact ⟨mul_nonneg hp.1 hn,(mul_le_of_le_one_left hn hp.2).trans (hc y)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.linear_surcharge_site
#print axioms StableHeat.Growth.Sampling.difference_range

