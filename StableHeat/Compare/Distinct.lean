import StableHeat.Compare.Cost

/-! A common deterministic terminal time at which the cutoffs fail the Cauchy criterion in probability. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u v : Cut.States} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


open Cut (Target States net Ordered evolve walk)
variable {D₀ : Target} {ϖ : World}

lemma divide_cost (hc : 0 < c) (hC : 0 < C) (x : ℝ) (h : c ≤ 2*(c/8 +
    (1/(8*C/c)*C + 8*C/c*x))) :
    c/4/(8*C/c) ≤ x := by
  have he : 1/(8*C/c)*C = c/8 := by field_simp
  rw [he] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

lemma Scheme.distinct (hs : Scheme a μ B K c D₀ H) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Lambda a < 1) (hc : 0 < c) (hk : 0 < K) :
    ∃ ξ > 0, ∀ b > 0, ∀ r > 0, ∃ d ∈ Ioo 0 r,
      ξ ≤ (base a).real (apart a d b μ (D₀.floor/2)) := by
  have hf := mul_pos D₀.offer_pos hc
  have hM := second_pos a B hk D₀ H
  let C := 8*second a B K D₀ H/(D₀.offer*c)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨D₀.offer*c/4/C,by positivity,fun b hb r hr => ?_⟩
  have he : 0 < D₀.offer*c/8 := by positivity
  obtain ⟨j,⟨U,hU,hj,hu⟩,hj'⟩ := (hs.and ((loss_lim ha hl hb μ).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
  have h₀ : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨d,hd,h⟩ := (h₀.and hu).exists
  refine ⟨d,hd,divide_cost hf hM _ ?_⟩
  have hi := h.budget hb he (by rw [hj]; exact hj'.le) hC
  rw [hU] at hi
  exact hi

theorem non_cauchy (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hp : p₀ a < 10/9) :
    ∃ r > 0, ∃ ξ > 0, ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ n, ξ ≤ (base a).real (apart a (d n) (grid n) μ r) := by
  obtain ⟨B,_,K,hK,c,hc,D₀,H,hs⟩ := scheme ha hl hμ hp
  obtain ⟨ξ,hξ,h⟩ := hs.distinct ha hl hc hK
  choose d hd he using fun n => h _ (grid_pos n) _ (grid_pos n)
  refine ⟨D₀.floor/2,div_pos D₀.floor_pos two_pos,ξ,hξ,d,fun n => (hd n).1,?_,he⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds grid_lim
    (fun n => (hd n).1.le) (fun n => (hd n).2.le)

end StableHeat.Selection
