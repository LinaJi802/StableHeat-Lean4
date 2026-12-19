import checks.MovingProfile

/-! Equation (4.11) at the level of the predictable rate. The compensator
contribution is an integral against the original stable mark measure. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {φ : ℝ → ℝ}

def bar (a r x : ℝ) (g φ : ℝ → ℝ) := pair g (zoom a r x φ)
def ratio (a D r x : ℝ) (f g φ : ℝ → ℝ) :=
  PiD D (infiniteTest a r x) f g (fun y => φ (coord r x y))
def killed (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  move a φ y - a * (StableHeat.F a y)^(1/p a) * φ y
def powerTest (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  (StableHeat.F a y)^(1/p a-1) * φ y
def yJump (a b D r x : ℝ) (f g φ : ℝ → ℝ) (q : ℝ × ℝ) :=
  let V := infiniteTest a r x
  (tilt b D (bg a V g q.1) (dx a V f g q.1) q.2 - 1) *
    (bg a (zoom a r x φ) g q.1 * q.2)

def yDrift (a b D r x : ℝ) (f g φ : ℝ → ℝ) :=
  bar a r x g (move a φ) + r * ∫ q, yJump a b D r x f g φ q ∂marks a

lemma jump_eq (ha : a ∈ Ioo (1:ℝ) 2) (b D r x f g φ) :
    yJump a b D r x f g φ =
      scaledField a (infiniteTest a r x) f g (relative a r x φ) (bgChange b D) := by
  funext q
  dsimp only [yJump,scaledField,field,bgChange,bg,base]
  rw [← rel_eq ha]
  ring

lemma ratio_power (ha : a ∈ Ioo (1:ℝ) 2) (D r x f g φ) :
    ratio a D r x f g (powerTest a φ) =
      PiD D (infiniteTest a r x) f g (fun y => potential a r x y * relative a r x φ y) := by
  unfold ratio
  congr 1
  funext y
  rw [powerTest,rpow_sub_one ((spectral.1 a ha).positive _).ne',relative,potential,coord]
  ring

lemma potential_data (ha : a ∈ Ioo (1:ℝ) 2) (r x) : Data (potential a r x) := by
  refine ⟨⟨?_,p a,fun y => ?_⟩,fun y => (potential_bound ha r x y).1⟩
  · exact ((Both.F_bb ha).meas.comp (show Measurable (coord r x) by unfold coord; fun_prop)).pow_const _
  · rw [abs_of_nonneg (potential_bound ha r x y).1]
    exact (potential_bound ha r x y).2

lemma killed_eq (S : Slice g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hφ : Data φ) (hm : BB (move a φ)) (x) :
    bar a r x g (killed a φ) = bar a r x g (move a φ) -
      a * pair g (fun y => potential a r x y * zoom a r x φ y) := by
  have hi := S.integral (zoom_bb hm a r x)
  have hj := S.integral (prod_data (potential_data ha r x) (zoom_data hφ hr a x)).toBB
  rw [bar,bar,pair,pair,pair,← integral_const_mul a,← integral_sub hi (hj.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [zoom,killed,potential,coord]
  ring

/-- On substitution of the tilted compensator, the predictable drift
operator satisfies (4.11) for every nonnegative test with bounded
profile and bounded (A+p)φ. -/
theorem gy (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hb : b ≤ 1)
    (hD : 0 < D) (hφ : Data φ) (hm : BB (move a φ)) (x) :
    Integrable (yJump a b D r x f g φ) (marks a) ∧
      yDrift a b D r x f g φ ≤ bar a r x g (killed a φ) +
        (p a)⁻¹ * ratio a D r x f g (powerTest a φ) := by
  have hn (y) : 0 ≤ relative a r x φ y :=
    div_nonneg (hφ.nn _) ((spectral.1 a ha).positive _).le
  have hV : Data (fun y => infiniteTest a r x y * relative a r x φ y) := by
    simp only [rel_eq ha]
    exact zoom_data hφ hr _ _
  obtain ⟨hi,he⟩ := background_change S ha hr hb hD (rel_meas ha hφ.meas r x) hn hV
  simp only [rel_eq ha] at he
  rw [yDrift,jump_eq ha,killed_eq S.low ha hr hφ hm,ratio_power ha,
    show (p a)⁻¹ = a-1 by simp [p]]
  unfold weighted at he
  exact ⟨hi,by linarith only [he]⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gy

