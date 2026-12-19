import StableHeat.Two.Second

/-! For a fixed coarser approximation the expected number of live points in the switching bands vanishes. -/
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

lemma eventually_small (ha : 0 < a) (hl : Lambda a < 1) (p : Mark) :
    ∀ᶠ j in atTop, ¬ valid a j p := by
  rcases le_or_gt p.2.2 0 with h|h
  · exact Eventually.of_forall fun _ hv => h.not_gt (hv.zpos ha hl)
  have he := (radius_lim ha).const_mul 2
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds h)] with j hj hp
  exact (not_lt.mpr (band_size ha hl hp.2).2) hj

def active (a b : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  flag (valid a j p ∧ p ∈ Cut.live a b 2 μ ω)
def loss (a b : ℝ) (μ : State) (j : ℕ) := counts a (active a b μ j)
lemma mactive (a b μ j) : Measurable (uncurry (active a b μ j)) :=
  mflag ((mvalid a j measurable_snd).inter (Cut.mlive ..))
lemma active_le (a b μ j ω p) :
    active a b μ j ω p ≤ flag (p ∈ Cut.live a b 2 μ ω) := by
  rw [active,flag_and]
  exact mul_le_of_le_one_left zero_le (flag_le _)

lemma active_total (a b μ ω) :
    (∫⁻ p, flag (p ∈ Cut.live a b 2 μ ω) ∂N ω) = N ω (Cut.live a b 2 μ ω) := by
  rw [flag_integral _ (I := fun p => p ∈ Cut.live a b 2 μ ω) ((measurable_const.prodMk
    measurable_id') (Cut.mlive ..)),ofPred_mem_eq]

lemma active_lim (ha : 0 < a) (hl : Lambda a < 1) (hf : N ω (Cut.live a b 2 μ ω) < ∞) :
    Tendsto (fun j => ∫⁻ p, active a b μ j ω p ∂N ω) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := N ω)]
  refine tendsto_lintegral_of_dominated_convergence (F := fun j p => active a b μ j ω p)
    (fun p => flag (p ∈ Cut.live a b 2 μ ω))
    (fun j => (mactive a b μ j).comp (measurable_const.prodMk measurable_id'))
    (fun j => ae_of_all _ (active_le a b μ j ω)) ((active_total a b μ ω).trans_lt hf).ne
    (ae_of_all _ fun p => ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_small ha hl p] with j hj
  exact (no (fun h => hj h.1)).symm

theorem loss_lim (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hb : 0 < b) (μ) :
    Tendsto (loss a b μ) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := base a)]
  refine tendsto_lintegral_of_dominated_convergence
    (F := fun j ω => ∫⁻ p, active a b μ j ω p ∂N ω) (fun ω => N ω (Cut.live a b 2 μ ω))
    (fun j => mN measurable_id' (mactive a b μ j))
    (fun j => ae_of_all _ fun ω => (lintegral_mono (active_le a b μ j ω)).trans_eq
      (active_total ..))
    ((Cut.count_bound ha hb μ 2).trans_lt (by finiteness)).ne ?_
  exact (Cut.finite_activity ha hb μ 2).mono fun _ hw =>
    active_lim (zero_lt_one.trans ha.1) hl hw

end StableHeat.Selection
