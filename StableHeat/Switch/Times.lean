import StableHeat.Success.Joint

/-! A common terminal time for every admitted perturbation and the bound in packing units. -/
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

def finish : ℝ := 7/4
def age (p : Mark) := finish - p.1
lemma age_eq (p q) : age p = (q.1-p.1)+age q := by unfold age; ring
lemma valid.time (hp : valid a j p) : p.1 ∈ Ioc (1:ℝ) (5/4) := hp.1.1
lemma valid.pos (hp : valid a j p) : 0 < p.1 := zero_lt_one.trans hp.time.1
lemma valid.age (hp : valid a j p) : Selection.age p ∈ Icc (1/2:ℝ) (3/4) := by
  unfold Selection.age finish
  constructor <;> linarith only [hp.time.1,hp.time.2]
lemma valid.zpos (hp : valid a j p) (ha : 0 < a) (hl : Lambda a < 1) : 0 < p.2.2 :=
  (radius_pos a j).trans_le (band_size ha hl hp.2).1
lemma valid.shorten (hp : valid a j p) (hj : 2 ≤ j) : Selection.age p ∈ Icc 0 (1-grid j) := by
  have hg : grid j ≤ 1/4 := (grid_anti hj).trans (by norm_num [grid])
  exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hp.age.1,hp.age.2.trans (by linarith only [hg])⟩
lemma valid.shell (hp : valid a j p) (hq : valid a j q) (ht : p.1 < q.1) :
    ∃ i, grid i < sep p q ∧ sep p q ≤ 2*grid i := by
  have hu : sep p q ≤ 1 := by
    rw [sep_le zero_le_one]
    constructor
    · rw [abs_of_pos (sub_pos.mpr ht)]
      linarith only [hp.time.1,hq.time.2]
    exact (abs_sub ..).trans ((add_le_add (slab_space hq.1) (slab_space hp.1)).trans (by norm_num))
  obtain ⟨i,h₁,h₂⟩ := grid_shell (sep_pos ht) hu
  exact ⟨i+1,h₁,h₂.trans_eq (by rw [Mix.grid_succ]; ring)⟩

def pairRate (D₀ : Target) (a : ℝ) (H : Bounds) := D₀.factor * major a H
lemma pairRate_pos (D₀ a H) : 0 < pairRate D₀ a H := mul_pos D₀.factor_pos (major_pos ..)

lemma necessary_bound (D₀ : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hb : net v ≤ major a H * weight a j)
    (hq : valid a j q) (ht : p.1 < q.1) (hr : grid i < sep p q) (hr' : sep p q ≤ 2*grid i) :
    base a (D₀.need a d p.2.1 q.2.1 (q.1-p.1) (age q) i u v) ≤
      ENNReal.ofReal (pairRate D₀ a H)*price D₀.power (weight a j) p q*ENNReal.ofReal (net u) := by
  have he := D₀.need_bound ha hd hu hv hq.age.1 (sub_nonneg.mpr ht.le) hr
  have hf := D₀.shell_bound (sep_pos ht) hr' measureReal_nonneg he
  have hm := mul_pos D₀.factor_pos (rpow_pos_of_pos (sep_pos ht) (-D₀.power))
  have hn := mul_pos (weight_pos a j) (rpow_pos_of_pos (sep_pos ht) (-D₀.power))
  rw [price_eq _ _ ht,← ENNReal.ofReal_mul (pairRate_pos ..).le,
    ← ENNReal.ofReal_mul (mul_pos (pairRate_pos ..) hn).le,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (mul_nonneg (mul_pos (pairRate_pos ..) hn).le hu.nn)]
  refine hf.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hu.nn) hm.le).trans_eq ?_)
  unfold pairRate
  ring

end StableHeat.Selection
