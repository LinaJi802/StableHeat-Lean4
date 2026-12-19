import checks.RelativeJump

/-! Integrate the extra intensity first in the stable mark, then in
space. Normalization by the full spread removes the singular factor. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def surcharge (a D : ℝ) (V W f g : ℝ → ℝ) (q : ℝ × ℝ) :=
  extraTilt D (bg a V g q.1) (dx a V f g q.1) (bg a W g q.1) q.2

lemma surcharge_meas (S : Scene f g) (hv : Data V) (hw : Data W) (a D) :
    Measurable (surcharge a D V W f g) := by
  have hm := hv.meas
  have hn := hw.meas
  have hx := S.high.meas
  have hy := S.low.meas
  unfold surcharge extraTilt boost bg dx base offset root
  fun_prop

lemma surcharge_sites (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D)
    (hv : Data V) (h : ∀ y, V y ≤ W y) (hc : ∀ y, W y ^ (a-1) - V y ^ (a-1) ≤ C) :
    ∀ᵐ y ∂volume,
      Integrable (fun z => surcharge a D V W f g (y,z)) (nu a) ∧
      (∀ᵐ z ∂nu a, 0 ≤ surcharge a D V W f g (y,z)) ∧
      (∫ z, surcharge a D V W f g (y,z) ∂nu a) ∈ Icc 0 (C/D*excess V f g y) := by
  filter_upwards [S.order] with y hy
  have hu := extra_site ha hD (S.low.nn y) hy (hv.nn y) (h y) (hc y)
  refine ⟨hu.1,?_,hu.2⟩
  filter_upwards [Levy.ae_pos a] with z hz
  exact (extra_major hD (dx_nn S ha hv hy)
    (mul_le_mul_of_nonneg_right (h y) (root_nonneg a (S.low.nn y))) hz.le).1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.surcharge_meas
#print axioms StableHeat.Growth.Sampling.surcharge_sites

