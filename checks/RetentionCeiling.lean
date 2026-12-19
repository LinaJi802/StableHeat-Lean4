import checks.RetentionBudget

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The upper bound for the averaged probability, uniform in ℓ. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q Q' : Windows Ω} {m : Ω → ℝ → ℝ} {u M : ℝ}
variable [IsProbabilityMeasure P]

theorem retention_ceiling (hl : 0 < l)
    (hk : AEMeasurable (Function.uncurry (Q.kept a b L M)) (P.prod (days l L)))
    (hc : ∀ᵐ w ∂P, costConstant a * costScale a δ b *
        (∫ u, Q.kept a b L M w u ∂days l L) ≤ 20*l) :
    costConstant a * costScale a δ b * bracketMean P (Q.kept a b L M) l L ≤ 20 := by
  let F := Q.kept a b L M
  have hi := finite_joint hk (ae_of_all _ fun _ => ae_of_all _ fun _ => Q.kept_range _ _ _ _ _ _)
  have he : costConstant a * costScale a δ b * (∫ w, ∫ u, F w u ∂days l L ∂P) ≤ 20*l := by
    rw [← integral_const_mul]
    exact (integral_mono_ae (hi.integral_prod_left.const_mul _) (integrable_const _) hc).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  rw [bracketMean,← mul_div_assoc,div_le_iff₀ hl]
  change costConstant a * costScale a δ b *
    (∫ w, ∫ u, Function.uncurry F (w,u) ∂days l L ∂P) ≤ 20*l at he
  rw [← integral_prod (Function.uncurry F) hi,integral_prod_symm _ hi] at he
  exact he

section
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {B K : ℝ}
local notation "Y₀" => yValue Y a h d b₀
local notation "L₀" => lValue X Y a h C b₀
local notation "J₀" => jValue X Y u u' a h b₀
local notation "Y₁" => ySpeed X Y u u' a h d b₀
local notation "L₁" => lSpeed X Y u u' a h C b₀

variable {ρ σ M q : ℝ}
local notation "H₂" => laplaceValue Y a b δ h b₀
local notation "H₃" => laplaceSpeed X Y u u' a b δ h b₀
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "P₃" => piSpeed X Y u u' a h C
local notation "U₃" => amount X a h δ b₀
local notation "V₃" => amount Y a h δ b₀
local notation "M₃" => piValue X Y a h (spatial a C) b₀
local notation "E₃" => Windows.kept Q₂ a b L₂ M b₀

lemma Live.charged_path (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (ht : Tests a d c B C K) (hg : (S₀).Good (ell h) (bracketConstant a))
    (hd : 0 < δ) (hb : exp 1 < b) (hh : h ≤ log b/b)
    (h₀ : WindowControl (ell h) τ₁ c B (K+ratioConstant a) Y₀ L₀ J₀ Y₁ L₁) :
    costConstant a * costScale a δ b *
      (∫ q, E₃ q ∂days (ell h) L₂) ≤ 20*ell h := by
  exact kept_charge (Q := Q₂) (period_pos hd (log_gt_one hb).le).le
    (large_b hb) hw.alpha h₀ (L.price_on_event hw hs hz ht hg hd hb hh)

end

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.retention_ceiling
#print axioms StableHeat.Growth.Sampling.Live.charged_path

