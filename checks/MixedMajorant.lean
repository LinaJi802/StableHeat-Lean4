import checks.SmallLogJumps
import checks.SpatialDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def mixedCap (D : ℝ) : Kernel := fun v x => mixedMark v (x/D)

def mixedSpace (a : ℝ) (V f g : ℝ → ℝ) (y : ℝ) :=
  V y ^ a * g y ^ (1-1/a) * (f y ^ (1/a) - g y ^ (1/a))

theorem major_point (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (x D : ℝ) :
    (∫ z, mixedCap D (base a y v) (offset a x y v) z ∂nu a) =
    (a*(a-1)/D) * (v^a * y^(1-1/a) * (x^(1/a)-y^(1/a))) := by
  have hp : 0 < a := zero_lt_one.trans ha.1
  have hh := (mixed_exact ha (mul_nonneg hv (root_nonneg a hy))
    (offset a x y v/D)).2
  unfold mixedCap base
  rw [hh,mul_rpow hv (root_nonneg a hy),rpow_split ha.1 hv,offset,root,root,
    ← Real.rpow_mul hy,show 1/a*(a-1)=1-1/a by field_simp]
  ring

theorem major_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (cross D) y ≤ bySite a V f g (mixedCap D) y ∧
      bySite a V f g (mixedCap D) y ≤ (a-1)*psi a D V f g y := by
  filter_upwards [S.order] with y hy
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  simp only [bySite,field,mixedCap]
  rw [(mixed_exact ha hn _).2]
  exact ⟨(cross_integral ha hD hn hp).2.2,
    mul_le_mul_of_nonneg_left (mixed ha.1 (S.low.nn y) hy (hv.nn y) hD)
      (sub_nonneg.mpr ha.1.le)⟩

theorem major_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (mixedCap D) := by
  refine of_bound (mark_field S hv a ?_) ((psi_int S ha hv D).const_mul (a-1)) ?_
  · unfold mixedCap mixedMark; fun_prop
  filter_upwards [S.order,major_ae S ha hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field, mixedCap]
    exact (mixed_exact ha hn (dx a V f g y / D)).1
  simp only [field, mixedCap]
  exact (Levy.ae_pos a).mono fun _ hz =>
    (cross_bound hD hn hp hz.le).1.trans (cross_bound hD hn hp hz.le).2

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.major_point
#print axioms StableHeat.Growth.Sampling.major_ae
#print axioms StableHeat.Growth.Sampling.major_regular

