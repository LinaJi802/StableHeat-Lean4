import StableHeat.Transfer.Compact

/-! The extra atom charges the prefix sums by a bounded geometric series, independently of the grid depth. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


local notation "P₀" => StableHeat.p

lemma obs_place (μ x) (hf : Data f) (hm : 0 ≤ m) :
    1 - Mix.Z (place μ x m) x f ≤ (1 - Mix.Z μ x f) + m*f 0 := by
  have hh := Mix.obs_nn μ x hf
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have h₂ := mul_nonneg hm (hf.nn 0)
  have h₃ := add_one_le_exp (-(m*f 0))
  have he : Mix.obs (place μ x m) x f = Mix.obs μ x f + m*f 0 := by
    rw [Mix.obs,Mix.obs,place_eval _ _ hm (Mix.center_data hf x).toBB]
    simp [Mix.center]
  rw [Mix.Z,Mix.Z,he,neg_add,exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (exp_pos (-Mix.obs μ x f)).le,
    mul_le_of_le_one_left h₂ h₁]

lemma bill_place (a μ x j) (hL : 0 ≤ L) (hm : 0 ≤ m) :
    Mix.bill a L x j (place μ x m) ≤ Mix.bill a L x j μ + L*m*grid (j+1)^(-P₀ a) := by
  have h := obs_place μ x (Mix.grid_local a hL le_rfl (j+1)).hg hm
  unfold Mix.bill
  refine h.trans (add_le_add le_rfl (le_of_eq ?_))
  simp only [Mix.test,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    exp_zero,mul_one]
  ring

lemma grid_double (ha : 1 < P₀ a) (j : ℕ) :
    2*grid j^(-P₀ a) ≤ grid (j+1)^(-P₀ a) := by
  rw [grid_succ_pow,mul_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos (grid_pos _) _).le
  have h : (1/2:ℝ)^(-(1:ℝ)) = 2 := by rw [rpow_neg (by norm_num),rpow_one]; norm_num
  exact h.symm.trans_le (show (1/2:ℝ)^(-(1:ℝ)) ≤ (1/2:ℝ)^(-P₀ a) from
    rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (neg_le_neg ha.le))

lemma ledger_grow (ha : 1 < P₀ a) (hL : 0 ≤ L) (hm : 0 ≤ m) (μ x j) :
    Mix.ledger a L x j (place μ x m) ≤ Mix.ledger a L x j μ + 2*(L*m)*grid j^(-P₀ a) := by
  induction j with
  | zero =>
    simp [Mix.ledger]
    positivity
  | succ n ih =>
    have hb := bill_place a μ x n hL hm
    have hg := mul_le_mul_of_nonneg_left (grid_double ha n) (mul_nonneg hL hm)
    simp only [Mix.ledger,Finset.sum_range_succ] at ih ⊢
    linarith only [ih,hb,hg]

lemma ledger_place (ha : 1 < P₀ a) (hL : 0 ≤ L) (hm : 0 ≤ m) (hb : m ≤ b*grid j^P₀ a)
    (hi : i ≤ j) (μ x) :
    Mix.ledger a L x i (place μ x m) ≤ Mix.ledger a L x i μ + 2*L*b := by
  refine (ledger_grow ha hL hm μ x i).trans (add_le_add le_rfl ?_)
  have hp := grid_pos j
  have he := rpow_le_rpow_of_nonpos hp (grid_anti hi) (by linarith : -P₀ a ≤ 0)
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(L*m))) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hL) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ grid j^(-P₀ a))) ?_
  rw [rpow_neg hp.le]
  have := rpow_pos_of_pos hp (P₀ a)
  exact le_of_eq (by field_simp)

end StableHeat.Cut
