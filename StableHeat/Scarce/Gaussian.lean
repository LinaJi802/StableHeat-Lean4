import StableHeat.Selection.Plenty

/-! Gaussian deficit with a small power loss. Splitting at unit scaled density avoids a moment assumption on the initial measure. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}


lemma young (hx : 0 ≤ x) (hδ : δ ∈ Icc (0:ℝ) 1) :
    x^δ ≤ 1+x := by
  rcases le_total x 1 with hl|hl
  · exact (rpow_le_one hx hl hδ.1).trans (le_add_of_nonneg_right hx)
  exact (rpow_le_rpow_of_exponent_le hl hδ.2).trans (by rw [rpow_one]; linarith)

lemma gaussian_split (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1)
    (ht : 0 < t) (x) :
    t^(-p₀ a)*exp (-((1-k/p₀ a)/2)*x^2) ≤
      t^(-k) * (1+t^(-p₀ a)*weight x) := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hn : 1-k/p₀ a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hp).mpr (hk.2.trans (one_lt_p ha).le)),
      sub_le_self _ (div_nonneg hk.1.le hp.le)⟩
  have hw : 0 < weight x := exp_pos _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (young (mul_pos (rpow_pos_of_pos ht (-p₀ a)) hw).le hn) (rpow_pos_of_pos ht (-k)).le)
  rw [mul_rpow (by positivity) hw.le,← rpow_mul ht.le,← mul_assoc,← rpow_add ht,
    show -k+-p₀ a*(1-k/p₀ a) = -p₀ a by field_simp; ring,weight,← Real.exp_mul]
  congr 2
  ring

lemma floor_test (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ b > 0, ∀ ε > 0, ∀ t ≥ ε, ∀ x y,
      t^(-p₀ a)*weight ((y-x)/√t) ≤ b*diracTest a (pulse a ε) t x y := by
  obtain ⟨D,hD,hd⟩ := finite_lower ha
  refine ⟨D⁻¹,by positivity,fun ε he t ht x y => ?_⟩
  have hp := he.trans_le ht
  have hv := hd (t/ε) ((one_le_div he).mpr ht) ((y-x)/√t)
  have hr : (t/ε)^γ a = pulse a ε * t^γ a := by
    rw [div_rpow hp.le he.le,Mix.pulse,rpow_neg he.le,div_eq_mul_inv,mul_comm]
  rw [finiteProfile,hr] at hv
  rw [diracTest,point_scaling ha (pulse_pos _ he).le hp,le_inv_mul_iff₀ hD,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

lemma pulse_rate (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < t) :
    (pulse a ε * t^γ a)^(-q₀ a (Lambda a)) = ε^ρ₀*t^(-ρ₀) := by
  rw [Mix.pulse,mul_rpow (by positivity) (by positivity),← rpow_mul he.le,← rpow_mul ht.le,
    neg_mul_neg,mul_neg,gamma_q ha]

lemma rare_deficit (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ b > 0, ∀ ε > 0, ∀ t ≥ ε, ∀ x y,
      infiniteTest a t x y - diracTest a (pulse a ε) t x y ≤
        C * (ε^ρ₀ * t^(-ρ₀-k)) * (1 + b*diracTest a (pulse a ε) t x y) := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hd : (1-k/p₀ a)/2 < 1/2 := by linarith [div_pos hk.1 hp]
  obtain ⟨C,hC,h⟩ := point_deficit ha hd
  obtain ⟨b,hb,hf⟩ := floor_test ha
  refine ⟨C,hC,b,hb,fun ε he t ht x y => ?_⟩
  have ht' := he.trans_le ht
  have hl := pulse_pos a he
  have hh := (h (pulse a ε*t^γ a) (by positivity) ((y-x)/√t)).2
  rw [pulse_rate ha he ht'] at hh
  rw [infiniteTest,diracTest,point_scaling ha hl.le ht',← mul_sub]
  refine (mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos ht' _).le).trans ?_
  have hu := (gaussian_split ha hk ht' ((y-x)/√t)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hf ε he t ht x y)) (rpow_pos_of_pos ht' _).le)
  rw [sub_eq_add_neg (-ρ₀),rpow_add ht' (-ρ₀)]
  rw [diracTest,point_scaling ha hl.le ht'] at hu
  have hu' := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ C*(ε^ρ₀*t^(-ρ₀)) by positivity)
  convert hu' using 1 <;> ring

end StableHeat.Selection
