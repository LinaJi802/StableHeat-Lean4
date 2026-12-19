import checks.RatioDrift

/-! The differential operator of the normalized spatial distribution.
The product identity keeps both factors of the mixed derivative. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {φ ψ : ℝ → ℝ}

def genF (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  gen φ y + deriv (StableHeat.F a) y / StableHeat.F a y * deriv φ y
def carrier (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) := StableHeat.F a y * φ y
def damp (a : ℝ) (y : ℝ) := StableHeat.F a y ^ (1/p a)

lemma move_product (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (a y) :
    move a (fun x => φ x * ψ x) y = move a φ y * ψ y + φ y * gen ψ y +
      deriv φ y * deriv ψ y := by
  have h₀ := hφ.differentiable (by norm_num)
  have h₁ := (hφ.deriv' (n := 1)).differentiable (by norm_num)
  have g₀ := hψ.differentiable (by norm_num)
  have g₁ := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have he : deriv (fun x => φ x*ψ x) = fun x => deriv φ x*ψ x+φ x*deriv ψ x := by
    funext x
    exact ((h₀ x).hasDerivAt.mul (g₀ x).hasDerivAt).deriv
  have hd := ((h₁ y).hasDerivAt.mul (g₀ y).hasDerivAt).add
    ((h₀ y).hasDerivAt.mul (g₁ y).hasDerivAt)
  simp only [move,gen,he]
  have hh : deriv (fun x => deriv φ x*ψ x+φ x*deriv ψ x) y =
      deriv (deriv φ) y*ψ y + deriv φ y*deriv ψ y +
        (deriv φ y*deriv ψ y+φ y*deriv (deriv ψ) y) := hd.deriv
  rw [hh]
  ring

lemma profile_move (ha : a ∈ Ioo (1:ℝ) 2) (y) :
    move a (StableHeat.F a) y = damp a y * StableHeat.F a y := by
  rw [move,gen,damp,show 1/p a = a-1 by simp [p],p,
    ← rpow_split ha.1 ((spectral.1 a ha).positive y).le]
  convert profile_equation ha y using 1
  ring

lemma conjugate (ha : a ∈ Ioo (1:ℝ) 2) (hφ : ContDiff ℝ 2 φ) (y) :
    move a (carrier a φ) y =
      StableHeat.F a y * (genF a φ y + damp a y * φ y) := by
  have hp := (spectral.1 a ha).positive y
  unfold carrier
  rw [move_product (spectral.1 a ha).smooth hφ,profile_move ha,genF]
  field_simp
  ring

def bell (y : ℝ) := exp (-(y^2)/4)
def spatial (a C y : ℝ) := C * bell y / StableHeat.F a y

lemma bell_data : Data bell := by
  have hp (x) : 0 ≤ bell x := (exp_pos _).le
  exact ⟨BB.of_nonneg (by unfold bell; fun_prop) hp
    (fun x => exp_le_one_iff.mpr (by linarith [sq_nonneg x])),hp⟩

lemma bell_deriv : deriv bell = fun x => -(x/2)*bell x := by
  funext x
  have he := ((((hasDerivAt_id' x).pow 2).neg).div_const 4).exp
  refine (he.congr_deriv ?_).deriv
  simp only [bell,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one]
  ring

lemma bell_move (a C y) :
    move a (fun x => C*bell x) y = (p a-1/4-y^2/8)*(C*bell y) := by
  have hc (x) : DifferentiableAt ℝ bell x := by unfold bell; fun_prop
  have he : deriv (fun x => C*bell x) = fun x => C * (-(x/2)*bell x) := by
    funext x; rw [((hc x).hasDerivAt.const_mul C).deriv,bell_deriv]
  have hh : HasDerivAt (fun x : ℝ => -(x/2)) (-(1/2)) y :=
    ((hasDerivAt_id' y).div_const 2).neg
  have hd : deriv (fun x => C * (-(x/2)*bell x)) y =
      C * (-(1/2)*bell y + -(y/2)*deriv bell y) :=
    ((hh.mul (hc y).hasDerivAt).const_mul C).deriv
  rw [move,gen,he,hd,bell_deriv]
  ring

lemma spatial_smooth (ha : a ∈ Ioo (1:ℝ) 2) (C) : ContDiff ℝ 2 (spatial a C) := by
  refine ContDiff.div ?_ (spectral.1 a ha).smooth (fun x => ((spectral.1 a ha).positive x).ne')
  unfold bell
  fun_prop

lemma carrier_spatial (ha : a ∈ Ioo (1:ℝ) 2) (C) :
    carrier a (spatial a C) = fun y => C*bell y := by
  funext y
  rw [carrier,spatial,mul_div_cancel₀ _ ((spectral.1 a ha).positive _).ne']

lemma spatial_gen (ha : a ∈ Ioo (1:ℝ) 2) (C y) :
    genF a (spatial a C) y = (p a-damp a y-1/4-y^2/8)*spatial a C y := by
  have hu := conjugate ha (spatial_smooth ha C) y
  rw [carrier_spatial ha,bell_move] at hu
  have he : C*bell y = StableHeat.F a y*spatial a C y :=
    (congrFun (carrier_spatial ha C) y).symm
  rw [he] at hu
  apply mul_left_cancel₀ ((spectral.1 a ha).positive y).ne'
  linarith only [hu]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.conjugate
#print axioms StableHeat.Growth.Sampling.spatial_gen

