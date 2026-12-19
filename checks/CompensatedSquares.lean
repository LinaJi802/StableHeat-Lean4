import checks.ClockCompensator

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def piBudget (a D r x : ℝ) (f g φ : ℝ → ℝ) :=
  (2*quadConstant a)*r*∫ y,
    star a D (infiniteTest a r x) f g y *
      ((φ (coord r x y))^2+(ratio a D r x f g φ)^2)

lemma MomentAt.physical {φ H : ℝ → ℝ} (hp : MomentAt a b D r x f g φ H)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hr : 0 < r) (hD : 0 < D) :
    let V := infiniteTest a r x
    let m := ratio a D r x f g φ
    let L := fun q => H (increment a D V f g (centered r x φ) m q)
    Integrable L (dIH a b D r V f g) ∧
    (∫ q, L q ∂dIH a b D r V f g) ≤ piBudget a D r x f g φ := by
  let V := infiniteTest a r x
  let m := ratio a D r x f g φ
  let L := fun q => H (increment a D V f g (centered r x φ) m q)
  have he := under_tilt S ha hb hr.le (infinite_data ha hr x) hD (H := L) hp.1
  refine ⟨he.1,he.2.le.trans ((mul_le_mul_of_nonneg_left hp.2.2 hr.le).trans_eq ?_)⟩
  have hh : (fun y => envelope (centered r x φ) m y * star a D V f g y) =
      fun y => 2*(star a D V f g y*((φ (coord r x y))^2+m^2)) := by
    funext y
    rw [envelope,centered]
    ring
  unfold piBudget
  unfold V m at hh
  rw [hh,integral_const_mul]
  ring

theorem Confining.pi_squares {K : ℝ} (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    let φ := spatial a C
    let m := ratio a D r x f g φ
    let Δ := increment a D V f g (centered r x φ) m
    let I := dIH a b D r V f g
    (Integrable (fun q => Δ q ^ 2) I ∧
      (∫ q, Δ q ^ 2 ∂I) ≤ piBudget a D r x f g φ) ∧
    (Integrable (fun q => logShift m (Δ q) ^ 2) I ∧
      (∫ q, logShift m (Δ q) ^ 2 ∂I) ≤ piBudget a D r x f g φ) := by
  obtain ⟨h₁,h₂,_⟩ := H.moments S ha hb hr he hD
  exact ⟨h₁.physical S ha hb.1 hr hD,h₂.physical S ha hb.1 hr hD⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.MomentAt.physical
#print axioms StableHeat.Growth.Sampling.Confining.pi_squares

