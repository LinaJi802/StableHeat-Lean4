import StableHeat.Switch.Expect

/-! The mean number of successes and the expected total terminal difference. -/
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

def victories (a d : ℝ) (μ : State) (B K : ℝ) (D₀ : Target) (U : Rule) (ω : World) :=
  ∫⁻ p, flag (U.hit a d μ B K D₀ ω p) ∂N ω
lemma mvictories (a d μ B K D₀) (U : Rule) :
    Measurable (victories a d μ B K D₀ U) :=
  mN measurable_id' (F := fun ω p => flag (U.hit a d μ B K D₀ ω p))
    (mflag (U.mhit _ _ _ _ _ _ measurable_fst measurable_snd))

namespace Selected
variable (hs : Selected a d μ B K U)
include hs

lemma total_terminal :
    counts a (fun ω p => flag (U.take a d μ B K ω p)*ENNReal.ofReal (U.finalM a d μ ω p)) =
      U.supply a d μ B K := by
  rw [U.supply_eq]
  refine U.from_future (F := fun p u w => ENNReal.ofReal (net (evolve a d u (age p) w)))
    ((mflag (U.mtake _ _ _ _ _ measurable_fst measurable_snd)).mul
      (U.mfinalM _ _ _ measurable_fst measurable_snd).ennreal_ofReal)
    (fun ω p h => by rw [no (fun e : U.take a d μ B K ω p => h e.1.1),zero_mul])
    (fun p => mwalk_net _ _ _ measurable_fst measurable_snd) ?_ ?_
  · intro p hp
    filter_upwards [wipe_ae a p.1,curve_start hs.ha hs.hl hs.hd.1 μ hp] with ω hw he
    rw [flag_eq (U.take_current ..),Rule.finalM,wipe_current,hw,effect,
      he _ ((by norm_num : (0:ℝ) ≤ 1/2).trans hp.age.1)]
  intro p ω hp hw
  exact mark_mean hs.ha hs.hd.1 (hs.launch hp.1 hw).1
    ((by norm_num : (0:ℝ) ≤ 1/2).trans hp.1.1.age.1)

lemma first (D₀ : Target) :
    (∫⁻ ω, victories a d μ B K D₀ U ω ∂base a) =
      U.average a d μ B K (fun p u => base a (D₀.success a d p.2.1 (age p) u)) := by
  refine U.from_future (X := fun ω p => flag (U.hit a d μ B K D₀ ω p))
    (F := fun p u w => flag (w ∈ D₀.success a d p.2.1 (age p) u))
    (mflag (U.mhit _ _ _ _ _ _ measurable_fst measurable_snd))
    (fun _ _ h => no (fun e => h e.1.1.1)) ?_ ?_ ?_
  · intro p
    exact mflag (D₀.mrecord (W₀ := fun e : States × World => walk a d e.1 e.2)
      measurable_const measurable_const (fun v hv => Cut.mwalk _ _ measurable_fst measurable_snd hv))
  · intro p hp
    filter_upwards [wipe_ae a p.1,curve_start hs.ha hs.hl hs.hd.1 μ hp] with ω hw he
    have ht := (by norm_num : (0:ℝ) ≤ 1/2).trans hp.age.1
    rw [flag_eq (U.hit_insert a d μ B K D₀ p hw),flag_and]
    exact congrArg (_ * ·) (flag_eq ⟨fun h => Cut.Target.record.congr h ht he,
      fun h => Cut.Target.record.congr h ht (fun r hr => (he r hr).symm)⟩)
  intro p ω h _
  exact flag_integral _ (I := fun w => w ∈ D₀.success a d p.2.1 (age p) (seed a d μ U.j ω p))
    ((flow a).le _ _ (D₀.read _ _ _ _ h.1.1.age.1))

lemma first_upper (D₀ : Target) :
    (∫⁻ ω, victories a d μ B K D₀ U ω ∂base a) ≤
      ENNReal.ofReal D₀.cost * U.supply a d μ B K := by
  rw [hs.first,U.supply_eq,U.average_mul _ _ _ _ _ _ ENNReal.ofReal_ne_top]
  exact U.average_mono fun _ _ h hw => D₀.upper hs.ha hs.hd.1 (hs.launch h.1 hw).1 h.1.1.age.1 _

end Selected

lemma Ready.first_lower (hr : Ready a d μ B K c D₀ U) :
    ENNReal.ofReal (D₀.offer*c) ≤ ∫⁻ ω, victories a d μ B K D₀ U ω ∂base a := by
  rw [ENNReal.ofReal_mul D₀.offer_pos.le,hr.toSelected.first]
  refine (mul_le_mul_right hr.supply _).trans ?_
  rw [U.supply_eq,U.average_mul _ _ _ _ _ _ ENNReal.ofReal_ne_top]
  refine U.average_mono fun p ω h hw => ?_
  rw [net_seed]
  exact hr.tests ω p h.1 hw

end StableHeat.Selection
