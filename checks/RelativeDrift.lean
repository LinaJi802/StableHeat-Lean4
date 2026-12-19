import checks.RelativeRate

/-! In the exponential ratio H the nonintegrable first powers of
the mark cancel before integration. The resulting generator is valid
for any two ordered nonnegative bounded tests V ≤ W. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def hJump (a l D : ℝ) (V W f g : ℝ → ℝ) (q : ℝ × ℝ) :=
  let v := bg a V g q.1
  let u := bg a W g q.1
  let z := q.2
  tilt l D v (dx a V f g q.1) z * (exp (-((u-v)*z))-1) + (u-v)*z

lemma hJump_eq (a l D V W f g) :
    hJump a l D V W f g =
      field a W f g levyTest - field a V f g levyTest -
      (fun q => l * surcharge a D V W f g q) := by
  funext q
  simp only [Pi.sub_apply,hJump,field,levyTest,surcharge,extra_identity,κ,tilt]
  have he (v u z : ℝ) : exp (-(v*z))*exp (-((u-v)*z)) = exp (-(u*z)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← he (bg a V g q.1) (bg a W g q.1) q.2]
  ring

def hValue (V W g : ℝ → ℝ) := exp (-(pair g W - pair g V))
def hDrift (a l D r : ℝ) (V W f g : ℝ → ℝ) :=
  hValue V W g * (-(U a r W g-U a r V g) +
    r * ∫ q, hJump a l D V W f g q ∂marks a)

lemma hDrift_eq (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hw : Data W)
    (hi : Integrable (surcharge a D V W f g) (marks a)) (l r : ℝ) :
    Integrable (hJump a l D V W f g) (marks a) ∧
    hDrift a l D r V W f g =
      -(l*r * ∫ q, surcharge a D V W f g q ∂marks a) * hValue V W g := by
  obtain ⟨h₁,e₁⟩ := levy_int S ha hv
  obtain ⟨h₂,e₂⟩ := levy_int S ha hw
  unfold regular at h₁ h₂
  rw [hJump_eq,hDrift,hJump_eq,integral_sub' (h₂.sub h₁) (hi.const_mul l),
    integral_sub' h₂ h₁,integral_const_mul,e₁,e₂,U,U]
  exact ⟨(h₂.sub h₁).sub (hi.const_mul l),by ring⟩

theorem hDrift_leak (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hw : Data W) (h : ∀ y, V y ≤ W y)
    (he : D = spread V f g) (hD : 0 < D) (hl : 0 ≤ l)
    (hr : 0 < r) (hc : ∀ y, r*(W y ^ (a-1)-V y ^ (a-1)) ≤ C) :
    Integrable (hJump a l D V W f g) (marks a) ∧
    hDrift a l D r V W f g ∈ Icc (-(l*C)*hValue V W g) 0 := by
  obtain ⟨hi,h₁,h₂⟩ := surcharge_bound S ha hv hw h he hD
    (fun y => (le_div_iff₀' hr).mpr (hc y))
  obtain ⟨hj,e⟩ := hDrift_eq S ha hv hw hi l r
  rw [e]
  have hp : 0 ≤ hValue V W g := (exp_pos _).le
  refine ⟨hj,mul_le_mul_of_nonneg_right (neg_le_neg ?_) hp,
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) h₁)) hp⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hr).mp h₂) hl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.hJump_eq
#print axioms StableHeat.Growth.Sampling.hDrift_leak
