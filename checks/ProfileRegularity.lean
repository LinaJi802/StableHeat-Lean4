import checks.GaussianThreeTests


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open scoped ContDiff

theorem profile_all_orders (ha : a ∈ Ioo (1:ℝ) 2) :
    ContDiff ℝ ∞ (StableHeat.F a) ∧ ContDiff ℝ ∞ (deriv (StableHeat.F a)) := by
  have hf := (spectral.1 a ha).smooth
  have h₀ := hf.differentiable (by norm_num)
  have h₁ := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have he : deriv (deriv (StableHeat.F a)) = fun x =>
      2*(StableHeat.F a x ^ a - StableHeat.F a x/(a-1)) - x*deriv (StableHeat.F a) x := by
    funext x
    linarith only [(spectral.1 a ha).ode x]
  suffices h : ∀ n : ℕ, ContDiff ℝ n (StableHeat.F a) ∧
      ContDiff ℝ n (deriv (StableHeat.F a)) from
    ⟨contDiff_infty.mpr fun n => (h n).1,contDiff_infty.mpr fun n => (h n).2⟩
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using And.intro h₀.continuous h₁.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
    refine ⟨⟨h₀,by simp,ih.2⟩,⟨h₁,by simp,?_⟩⟩
    rw [he]
    exact (contDiff_const.mul ((ih.1.rpow_const_of_ne (p := a)
      (fun y => ((spectral.1 a ha).positive y).ne')).sub
        (ih.1.div_const (a-1)))).sub (contDiff_id.mul ih.2)

theorem decaysTwo.toSmooth {φ : ℝ → ℝ} (h : decaysTwo φ)
    (hc : ContDiff ℝ ∞ φ) : Smooth φ := by
  obtain ⟨C,hC,hb⟩ := h.2
  refine ⟨hc,C,hC.le,fun x => ?_⟩
  have h₁ := (hb x).trans (mul_le_of_le_one_right hC.le
    (exp_le_one_iff.mpr (by linarith [sq_nonneg x])))
  unfold lap
  have h₂ := abs_nonneg (φ x)
  have h₃ := abs_nonneg (deriv φ x)
  have h₄ := abs_nonneg (deriv (deriv φ) x)
  exact ⟨by linarith,by linarith,by linarith⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.profile_all_orders
#print axioms StableHeat.Growth.Sampling.decaysTwo.toSmooth

