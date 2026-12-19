import checks.BackgroundMark

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Scaling the old-mass second moment. The same power of F occurs
in both the old-mass and the excess-mass contribution. -/
variable {φ : ℝ → ℝ}

def sqRelative (a r x : ℝ) (φ : ℝ → ℝ) (y : ℝ) := (relative a r x φ y)^2
def sqTest (a : ℝ) (φ : ℝ → ℝ) := powerTest a (fun y => φ y ^ 2)

lemma sq_rel_eq (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x y φ) :
    r * source a (infiniteTest a r x) y * sqRelative a r x φ y =
      zoom a r x (sqTest a φ) y := by
  have hF := (spectral.1 a ha).positive (coord r x y)
  rw [source,rpow_split ha.1 ((infinite_data ha hr x).nn y),← mul_assoc,scaled ha hr,
    zoom,sqTest,powerTest,rpow_sub_one hF.ne',sqRelative,relative]
  change StableHeat.F a (coord r x y) ^ (1/p a) *
    (r^(-p a)*StableHeat.F a (coord r x y)) * _ = _
  field_simp

lemma sq_major (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x y φ D f g) :
    let W := zoom a r x (sqTest a φ)
    r * (sqRelative a r x φ y * oldMajor a D (infiniteTest a r x) f g y) =
      a*(a-1)*(g y*W y) + 4*(excess W f g y / D) := by
  dsimp only [oldMajor,psi,excess]
  rw [← sq_rel_eq ha hr]
  ring

lemma sq_major_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hi : Data (sqTest a φ)) (x D) :
    let W := zoom a r x (sqTest a φ)
    let B := fun y => sqRelative a r x φ y * oldMajor a D (infiniteTest a r x) f g y
    Integrable B ∧ r * (∫ y, B y) =
      a*(a-1)*bar a r x g (sqTest a φ) + 4*(spread W f g / D) := by
  have hw := zoom_data hi hr a x
  have hj := (S.low.integral hw.toBB).const_mul (a*(a-1))
  obtain ⟨hk,he⟩ := excess_int S hw
  have hu := (hk.div_const D).const_mul 4
  have h := hj.add hu
  dsimp only
  constructor
  · refine (h.div_const r).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply,← sq_major ha hr,mul_div_cancel_left₀ _ hr.ne']
  · rw [← integral_const_mul]
    refine (integral_congr_ae (ae_of_all _ fun y => sq_major ha hr x y φ D f g)).trans ?_
    rw [integral_add hj hu,integral_const_mul,integral_const_mul,integral_div,he]
    rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.sq_rel_eq
#print axioms StableHeat.Growth.Sampling.sq_major
#print axioms StableHeat.Growth.Sampling.sq_major_int

