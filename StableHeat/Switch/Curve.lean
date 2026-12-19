import StableHeat.Switch.Choose

/-! Paths of the two alternatives with the same original background. -/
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

def curve (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) (r : ℝ) : States :=
  (Cut.state a d μ (p.1+r) (mark a ω (hiPoint a j p)),
    Cut.state a d μ (p.1+r) (mark a ω (loPoint a j p)))
def wins (a d : ℝ) (μ : State) (j : ℕ) (D₀ : Target) (ω : World) (p : Mark) : Prop :=
  D₀.record p.2.1 (age p) (curve a d μ j ω p)
def effect (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  net (curve a d μ j ω p (age p))

lemma mage (hp : Measurable P) : Measurable fun e => age (P e) := measurable_const.sub hp.fst
lemma mcurve (a d μ j) (hw : Measurable w) (hp : Measurable P) {τ : E → ℝ} (ht : Measurable τ) :
    Measurable fun e => curve a d μ j (w e) (P e) (τ e) :=
  (Cut.mstate _ _ _ (hp.fst.add ht) (madd _ hw ((mhi ..).comp hp))).prodMk
    (Cut.mstate _ _ _ (hp.fst.add ht) (madd _ hw ((mlo ..).comp hp)))
lemma mwins (a d μ j) (D₀ : Target) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | wins a d μ j D₀ (w e) (P e)} :=
  D₀.mrecord (W₀ := fun e => curve a d μ j (w e) (P e)) (mage hp) hp.snd.fst
    (fun _ ht => mcurve _ _ _ _ hw hp ht)
lemma meffect (a d μ j) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => effect a d μ j (w e) (P e) := Cut.mnet (mcurve _ _ _ _ hw hp (mage hp))

lemma curve_order (ha : 0 < a) (hl : Lambda a < 1) (hd : 0 ≤ d) (hp : valid a j p)
    (h₁ : Cut.Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Cut.Good a d μ (mark a ω (loPoint a j p))) (r) :
    Ordered (curve a d μ j ω p r) :=
  Cut.state_mark_order ha hd (hp.size ha hl).2.1 h₂ h₁ _

lemma curve_regular (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 ≤ p.1)
    (h₁ : Cut.Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Cut.Good a d μ (mark a ω (loPoint a j p))) :
    Cut.regularPair (curve a d μ j ω p) :=
  (h₁.after ha hd ht).continuous_comp₂ (φ := Prod.mk) (h₂.after ha hd ht) continuous_id'

lemma curve_start (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ) (hp : valid a j p) :
    ∀ᵐ ω ∂base a, ∀ r, 0 ≤ r →
      curve a d μ j ω p r = evolve a d (seed a d μ j ω p) r (future a p.1 ω) := by
  obtain ⟨h₁,h₂,_⟩ := hp.size (zero_lt_one.trans ha.1) hl
  filter_upwards [post_jump (p := hiPoint a j p) ha hd μ hp.pos (h₁.le.trans h₂),
    post_jump (p := loPoint a j p) ha hd μ hp.pos h₁.le] with ω R R' r hr
  exact Prod.ext (R.state_eq hr) (R'.state_eq hr)

lemma curve_swap (ha : 0 < a) (hl : Lambda a < 1) (hp : valid a j p) (d μ ω) :
    curve a d μ j ω (swPoint a j p) = curve a d μ j ω p := by
  obtain ⟨_,h,h',_⟩ := hp.sw ha hl
  unfold curve
  rw [h,h']
  rfl

namespace Rule
variable (U : Rule)
def hit (a d : ℝ) (μ : State) (B K : ℝ) (D₀ : Target) (ω : World) (p : Mark) :=
  U.take a d μ B K ω p ∧ wins a d μ U.j D₀ (wipe p.1 ω) p
def finalM (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  effect a d μ U.j (wipe p.1 ω) p
lemma mhit (a d μ B K D₀) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | U.hit a d μ B K D₀ (w e) (P e)} :=
  (U.mtake _ _ _ _ _ hw hp).inter (mwins _ _ _ _ D₀ (mwipe hp.fst hw) hp)
lemma mfinalM (a d μ) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => U.finalM a d μ (w e) (P e) :=
  meffect _ _ _ _ (mwipe hp.fst hw) hp
lemma mmassAt (a d μ) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => U.massAt a d μ (w e) (P e) :=
  mcredit _ _ _ _ (mwipe hp.fst hw) hp
lemma hit_insert (a d μ B K D₀ p) (hw : wipe p.1 ω = ω) :
    U.hit a d μ B K D₀ (mark a ω p) p ↔ U.take a d μ B K ω p ∧ wins a d μ U.j D₀ ω p := by
  rw [hit,take_current,wipe_current,hw]

end Rule
end StableHeat.Selection
