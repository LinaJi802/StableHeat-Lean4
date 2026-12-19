import checks.OmittingLocalTests
import checks.ObservedChanges

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


open SPDE

theorem B_by_price (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < β) :
    ∃ C > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
      Gaussian β L f → Data g → ∀ t > 0, ∀ x,
      B a (pulse a ε) g t x ≤ exp (C * L^(a-1)) * B a (pulse a ε) (withTest a h g f) t x := by
  obtain ⟨D,hD,hd⟩ := remove_on_times ha hb
  have ht' := (theta_range ha).1
  refine ⟨D * (1 + (θ a)⁻¹),by positivity,?_⟩
  intro ε h L f g he hh hL hf hg t ht x
  have hp := he.trans_le hh
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  have J : Local a (max 1 (1/β)) L h (test a h f) :=
    local_test hb (le_max_left ..) (le_max_right ..) hf.1 hL hf.2 hp
  obtain ⟨v,hv,hc⟩ := (hd he hh hL hf hg univ MeasurableSet.univ).2
  have ho (V W : SpaceTime) : omitOn univ V W = V := by
    ext s; simp [omitOn]
  have hv' : FromZero K (rateAt a (pulse a ε) g) v := by
    rw [ho] at hv
    exact hv
  rw [H.B_initial.unique hv' ht x]
  refine (hc t ht x).2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    ((H.plus J.hg).B_bounds ht x).1)
  rw [inter_univ]
  exact (mul_le_mul_of_nonneg_left
    (price_subset ha hp (Ioc_subset_Ioi_self (b := (0:ℝ)) (a := t))).2
    (by positivity : 0 ≤ D * L^(a-1))).trans_eq (by ring)

theorem obs_B_by_price (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < β) :
    ∃ C > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
      Gaussian β L f → Data g → ∀ t > 0, ∀ μ x,
      exp (-(C * L^(a-1))) * obs μ x (B a (pulse a ε) g t) ≤
        obs μ x (B a (pulse a ε) (withTest a h g f) t) := by
  obtain ⟨C,hC,hc⟩ := B_by_price ha hb
  refine ⟨C,hC,?_⟩
  intro ε h L f g he hh hL hf hg t ht μ x
  have J : Local a (max 1 (1/β)) L h (test a h f) :=
    local_test hb (le_max_left ..) (le_max_right ..) hf.1 hL hf.2 (he.trans_le hh)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),← obs_scale]
  exact ordered_obs μ x (terminal_data ha he ht hg)
    ((terminal_data ha he ht (hg.add J.hg)).scale (exp_pos _).le)
    (hc he hh hL hf hg _ ht)

end StableHeat.Mix

#print axioms StableHeat.Mix.B_by_price
#print axioms StableHeat.Mix.obs_B_by_price

