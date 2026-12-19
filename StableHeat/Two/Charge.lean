import StableHeat.Two.Typical

/-! Conditional charging of joint success to the terminal difference of the earlier point. -/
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

abbrev TwoSeeds := States × States

def needValue (D₀ : Target) (a d : ℝ) (p q : Mark) (i : ℕ) (v : TwoSeeds) (w : World) :=
  flag (w ∈ D₀.need a d p.2.1 q.2.1 (q.1-p.1) (age q) i v.1 v.2)
def unitPrice (D₀ : Target) (a : ℝ) (U : Rule) (p q : Mark) :=
  ENNReal.ofReal (pairRate D₀ a U.H)*price D₀.power (weight a U.j) p q
def payValue (D₀ : Target) (a d : ℝ) (U : Rule) (p q : Mark) (v : TwoSeeds) (w : World) :=
  unitPrice D₀ a U p q * ENNReal.ofReal (net (evolve a d v.1 (age q) w))

lemma mneedValue (D₀ : Target) (a d p q i) :
    Measurable (uncurry (needValue D₀ a d p q i)) :=
  mflag (D₀.mneed _ _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)
lemma mpayValue (D₀ a d U p q) :
    Measurable (uncurry (payValue D₀ a d U p q)) :=
  measurable_const.mul (mwalk_net _ _ _ measurable_fst.fst measurable_snd)

lemma Typical.charge (h : Typical a d μ U.j ω p q)
    (hs : Selected a d μ B K U) (hb : U.both a d μ B K p q ω)
    (D₀ : Target) (hr : grid i < sep p q) (hr' : sep p q ≤ 2*grid i) :
    (∫⁻ w, needValue D₀ a d p q i (atSecond a d μ U.j p q ω) w ∂base a) ≤
      ∫⁻ w, payValue D₀ a d U p q (atSecond a d μ U.j p q ω) w ∂base a := by
  obtain ⟨ho,hv⟩ := h.launch hs hb
  have he := necessary_bound D₀ hs.ha hs.hd.1 h.ho ho hv hb.2.1.1 h.ht hr hr'
  unfold needValue payValue atSecond
  dsimp only
  rw [flag_integral _ (I := fun w => w ∈ D₀.need a d p.2.1 q.2.1 (q.1-p.1) (age q)
      i (earlier a d μ U.j ω p q) (laterSeed a d μ U.j ω p q))
      (D₀.mneed _ _ _ _ _ _ _ measurable_const measurable_const measurable_id'),
    ofPred_mem_eq,lintegral_const_mul _ (mwalk_net _ _ _ measurable_const measurable_id'),
    mark_mean hs.ha hs.hd.1 h.ho ((by norm_num : (0:ℝ) ≤ 1/2).trans hb.2.1.1.age.1)]
  exact he

def restrictedValue (a d : ℝ) (μ : State) (U : Rule) (B K : ℝ) (p q : Mark)
    (φ : TwoSeeds → World → ℝ≥0∞) (ω : World) :=
  flag (U.both a d μ B K p q ω) * φ (atSecond a d μ U.j p q ω) (future a q.1 ω)

lemma charge_back (hs : Selected a d μ B K U) (ht : p.1 < q.1) (hq : valid a U.j q)
    (h : ∀ᵐ ω ∂base a, Typical a d μ U.j ω p q)
    (D₀ : Target) (hr : grid i < sep p q) (hr' : sep p q ≤ 2*grid i) :
    (∫⁻ ω, restrictedValue a d μ U B K p q (needValue D₀ a d p q i) ω ∂base a) ≤
      ∫⁻ ω, restrictedValue a d μ U B K p q (payValue D₀ a d U p q) ω ∂base a := by
  have hi := U.both_past a d μ B K ht.le
  have hm := second_past a d μ U.j p q
  unfold restrictedValue
  rw [future_weighted hq.pos.le hi hm (mneedValue ..),
    future_weighted hq.pos.le hi hm (mpayValue ..)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hw
  by_cases hb : U.both a d μ B K p q ω
  · exact mul_le_mul_right (hw.charge hs hb D₀ hr hr') _
  rw [no hb,zero_mul,zero_mul]

end StableHeat.Selection
