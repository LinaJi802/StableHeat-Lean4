import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Rates, threshold and cutoff parameters
TeX (eq:rates), (eq:exponents), (eq:packingparams) and the intermediate
value argument in Theorem 1.2. All terminating decimals are exact fractions.
-/
noncomputable section
namespace StableHeat
open Set Filter Topology

def lower : ℝ := 191668358684080516 / 100000000000000000
def upper : ℝ := 191668358684080517 / 100000000000000000
def p (a : ℝ) := 1 / (a - 1)
def γ (a : ℝ) := p a - 1/2
def ρ (a l : ℝ) := l + 1/2 - p a
def q (a l : ℝ) := 2 * (a - 1) * ρ a l / (3 - a)

theorem endpoints : 19/10 < lower ∧ lower < upper ∧ upper < 2 ∧
    upper - lower = 1 / 10 ^ 17 := by
  norm_num [lower, upper]

theorem one_lt_p {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) : 1 < p a := by
  rw [p, lt_div_iff₀ (sub_pos.mpr ha.1)]
  linarith [ha.2]

theorem gamma_pos {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) : 0 < γ a := by
  unfold γ
  linarith [one_lt_p ha]

theorem gamma_mul {a : ℝ} (ha : 1 < a) : γ a * (a-1) = (3-a)/2 := by
  have h := sub_ne_zero.mpr ha.ne'
  unfold γ p
  field_simp
  ring

theorem gamma_q {a l : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) :
    γ a * q a l = ρ a l := by
  have h : 0 < 3-a := by linarith [ha.2]
  rw [q, ← mul_div_assoc, div_eq_iff h.ne']
  linear_combination 2 * ρ a l * gamma_mul ha.1

theorem scaling_identities {a l : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) :
    γ a * (1 + q a l) = l ∧
    (1-a)/2 + γ a * (2 + q a l - a) = l - 1 ∧
    (1-a)/2 + (2-a) * γ a = l - 1 - ρ a l ∧
    (3/2 + γ a) / a = p a ∧
    3 - 2 * ρ a l - 2 * p a = 2 * (1 - l) := by
  have u : γ a + ρ a l = l := by unfold γ ρ; ring
  have v := gamma_mul ha.1
  have w : γ a = p a - 1/2 := rfl
  have z := gamma_q (l := l) ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination u + z
  · linear_combination u + z - v
  · linear_combination u - v
  · rw [div_eq_iff (by linarith [ha.1] : a ≠ 0)]
    linear_combination -v + a * w
  · unfold ρ; ring

/-- From the two strict variational bounds in Proposition 2.3. -/
theorem exponent_bounds {a l : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (hlo : γ a < l) (hhi : l < p a) :
    0 < ρ a l ∧ ρ a l < 1/2 ∧ 0 < q a l ∧
    q a l < (a-1)/(3-a) ∧ (a-1)/(3-a) < a-1 := by
  have h : 0 < 3-a := by linarith [ha.2]
  have k := sub_pos.mpr ha.1
  have r : 0 < ρ a l := by unfold ρ; unfold γ at hlo; linarith
  have s : ρ a l < 1/2 := by unfold ρ; linarith
  refine ⟨r, s, div_pos (mul_pos (by positivity) r) h, ?_, ?_⟩
  · apply (div_lt_div_iff_of_pos_right h).mpr
    nlinarith
  · rw [div_lt_iff₀ h]
    nlinarith [ha.2]

theorem packing_iff (a l : ℝ) :
    (∃ B β δ : ℝ, 2*p a < B ∧ B < 3 - 2*ρ a l ∧
      p a < β ∧ β < B/2 ∧ 0 < δ ∧ (2+δ)*β < B) ↔ l < 1 := by
  have eqn : 3 - 2*ρ a l - 2*p a = 2*(1-l) := by unfold ρ; ring
  constructor
  · rintro ⟨B, β, δ, h, h', _⟩
    linarith
  intro h
  obtain ⟨B, hB, hB'⟩ := exists_between (show 2*p a < 3-2*ρ a l by linarith)
  obtain ⟨β, hb, hb'⟩ := exists_between (show p a < B/2 by linarith)
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, (2+δ)*β < B := by
    have c : Continuous (fun δ : ℝ => (2+δ)*β) := by fun_prop
    exact (c.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (by linarith : (2 + (0:ℝ))*β < B))
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and ev).exists
  exact ⟨B,β,δ,hB,hB',hb,hb',hδ,hδ'⟩

/-- The assertion contains uniqueness in the full interval (1,2). -/
structure Crossing (L : ℝ → ℝ) (c : ℝ) : Prop where
  bracket : c ∈ Ioo lower upper
  domain : c ∈ Ioo 1 2
  at_c : L c = 1
  unique : ∀ a ∈ Ioo (1 : ℝ) 2, L a = 1 → a = c
  left : ∀ a ∈ Ioo (1 : ℝ) 2, 1 ≤ L a ↔ a ≤ c
  right : ∀ a ∈ Ioo (1 : ℝ) 2, L a < 1 ↔ c < a

theorem crossing_of_signs {L : ℝ → ℝ} (hc : ContinuousOn L (Ioo 1 2))
    (hd : StrictAntiOn L (Ioo 1 2)) (hl : 1 < L lower) (hu : L upper < 1) :
    ∃! c, Crossing L c := by
  obtain ⟨h1,h2,h3,_⟩ := endpoints
  have sub : Icc lower upper ⊆ Ioo (1:ℝ) 2 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' h2.le (hc.mono sub)
    (show (1:ℝ) ∈ Icc (L upper) (L lower) from ⟨hu.le,hl.le⟩)
  have m := sub hc'
  have b : c ∈ Ioo lower upper := by
    exact ⟨hc'.1.lt_of_ne (fun e => hl.ne (e ▸ he : L lower = 1).symm),
      hc'.2.lt_of_ne (fun e => hu.ne (e ▸ he : L upper = 1))⟩
  have uq : ∀ a ∈ Ioo (1:ℝ) 2, L a = 1 → a = c :=
    fun a ha e => hd.injOn ha m (e.trans he.symm)
  refine ⟨c, ⟨b,m,he,uq,?_,?_⟩, fun y hy => uq y hy.domain hy.at_c⟩
  · intro a ha
    simpa only [he] using hd.le_iff_ge m ha
  · intro a ha
    simpa only [he] using hd.lt_iff_gt ha m

theorem Crossing.growth_range {a c : ℝ} {L : ℝ → ℝ} (h : Crossing L c)
    (ha : a ∈ Ioo (1 : ℝ) 2) (hl : L a < 1) :
    1 < p a ∧ p a < 10/9 := by
  refine ⟨one_lt_p ha, ?_⟩
  rw [p, div_lt_iff₀ (sub_pos.mpr ha.1)]
  linarith [endpoints.1, h.bracket.1, (h.right a ha).mp hl]

end StableHeat
