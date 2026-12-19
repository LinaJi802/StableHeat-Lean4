import StableHeat.Compare.Exchange

/-! A first and second moment inequality with an explicit probability term. -/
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

lemma flag_split (P : Prop) (x : ℝ≥0∞) (hc : 0 < C) :
    flag P * x ≤ ENNReal.ofReal (1/C)*x^2 + ENNReal.ofReal C * flag P := by
  by_cases h : P
  · rw [yes h,one_mul,mul_one]
    rcases le_total x (ENNReal.ofReal C) with he|he
    · exact le_add_left he
    refine le_add_right ?_
    rw [sq,← mul_assoc]
    refine le_mul_of_one_le_left zero_le ?_
    refine le_trans ?_ (mul_le_mul_right he _)
    rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one]
  rw [no h,zero_mul]
  exact zero_le

lemma hit_price (a d b μ B K D₀ U) :
    counts a (priceOfHit a d b μ B K D₀ U) =
      loss a b μ U.j + ∫⁻ ω, flag (ω ∈ apart a d b μ (D₀.floor/2)) *
        victories a d μ B K D₀ U ω ∂base a := by
  unfold counts loss
  have hm := mN measurable_id' (mactive a b μ U.j)
  rw [counts,← lintegral_add_left (f := fun ω => ∫⁻ p, active a b μ U.j ω p ∂N ω) hm]
  refine lintegral_congr fun ω => ?_
  have hn : Measurable (active a b μ U.j ω) :=
    (mactive ..).comp (measurable_const.prodMk measurable_id')
  unfold priceOfHit
  rw [victories,← lintegral_const_mul' _ _ (flag_fin _),lintegral_add_left hn]

lemma Ready.hit_cost (hr : Ready a d μ B K c D₀ U) (b) (hc : 0 < C) :
    counts a (priceOfHit a d b μ B K D₀ U) ≤ loss a b μ U.j +
      (ENNReal.ofReal (1/C)*ENNReal.ofReal (second a B K D₀ U.H) +
        ENNReal.ofReal C * base a (apart a d b μ (D₀.floor/2))) := by
  rw [hit_price]
  refine add_le_add le_rfl ((lintegral_mono (fun ω => flag_split
    (ω ∈ apart a d b μ (D₀.floor/2)) (victories a d μ B K D₀ U ω) hc)).trans ?_)
  have hm : Measurable (fun ω => ENNReal.ofReal (1/C)*victories a d μ B K D₀ U ω ^ 2) :=
    measurable_const.mul ((mvictories ..).pow_const _)
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,flag_integral _ (I := fun ω =>
      ω ∈ apart a d b μ (D₀.floor/2)) (mapart ..),ofPred_mem_eq]
  exact add_le_add (mul_le_mul_right hr.second_moment _) le_rfl

lemma Ready.budget (hr : Ready a d μ B K c D₀ U) (hb : 0 < b)
    (he : 0 < ε) (hl : loss a b μ U.j ≤ ENNReal.ofReal ε) (hc : 0 < C) :
    D₀.offer*c ≤ 2*(ε + (1/C*second a B K D₀ U.H +
      C*(base a).real (apart a d b μ (D₀.floor/2)))) := by
  have hi := (hr.first_lower.trans (moving_cost hr.toSelected hb D₀)).trans
    (add_le_add (hr.hit_cost b hc) (hr.hit_cost b hc))
  have hm := second_pos a B hr.hK D₀ U.H
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul two_pos.le,double_real]
  refine hi.trans (add_le_add ?_ ?_) <;>
    rw [ENNReal.ofReal_add he.le (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hc.le,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] <;>
      exact add_le_add hl le_rfl

end StableHeat.Selection
