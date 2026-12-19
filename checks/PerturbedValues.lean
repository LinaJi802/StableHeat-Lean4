import checks.ConstantPerturbation

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

variable (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero)
include H hF

lemma trial_pair (hk : 0 ≤ k) (hr : r ∈ Icc (0:ℝ) 1) :
    Integrable (trial Y Y k T F r) P ∧ Integrable (trial X Y k T F r) P := by
  have hf : Data (F (T-r)) := ⟨hF.base.bb _,hF.nn _⟩
  exact ⟨Dynkin.obs_int (H.low.shrink hr.2) (H.low.shrink hr.2) (constant_data hk) hf hr.1,
    Dynkin.obs_int (H.high.shrink hr.2) (H.low.shrink hr.2) (constant_data hk) hf hr.1⟩

lemma change_limit (hr : r ∈ Icc (0:ℝ) 1) (A : Set Ω) (T) :
    Tendsto (fun k => ∫ w in A, changeAt X Y k T F r w ∂P) (𝓝[>] 0)
        (𝓝 (∫ w in A, Mₜ r w * reading Y T F r w ∂P)) := by
  have hk : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k := self_mem_nhdsWithin
  have hf : Data (F (T-r)) := ⟨hF.base.bb _,hF.nn _⟩
  have hi := ((H.high.shrink hr.2).mass_bound hr.1).1
  have hj := ((H.low.shrink hr.2).mass_bound hr.1).1
  refine tendsto_integral_filter_of_dominated_convergence
      (fun w => mass (X r w)+mass (Y r w)) ?_ ?_ (hi.add hj).integrableOn ?_
  · filter_upwards [hk] with k hk
    obtain ⟨h₁,h₂⟩ := trial_pair (T := T) (H := H) hF hk.le hr
    exact (((h₁.sub h₂).div_const k).integrableOn).aestronglyMeasurable
  · filter_upwards [hk] with k hk
    filter_upwards with w
    have h₀ : reading Y T F r w ∈ Icc (0:ℝ) 1 := obs_mem _ hf
    have h₁ := massTest_mem hk (mass_nn (X r w))
    have h₂ := massTest_mem hk (mass_nn (Y r w))
    rw [Real.norm_eq_abs,change_eq,abs_mul,abs_of_nonneg h₀.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) h₀.2).trans ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg h₁.1,abs_of_nonneg h₂.1]
    exact add_le_add h₁.2 h₂.2
  filter_upwards with w
  simp only [change_eq]
  exact ((massTest_limit _).sub (massTest_limit _)).mul_const _

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.trial_pair
#print axioms StableHeat.Growth.Dyadic.change_limit

