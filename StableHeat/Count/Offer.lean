import StableHeat.Count.Flag

/-! Proposals, decisions, and invariance under insertion of current or later points. -/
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

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}


def valid (a : ℝ) (j : ℕ) (p : Mark) := (p.1,p.2.1) ∈ slab ∧ p.2.2 ∈ band a j
def sep (p q : Mark) := distance (q.1-p.1) (q.2.1-p.2.1)
def price (B w : ℝ) (p q : Mark) :=
  flag (p.1 < q.1)*ENNReal.ofReal (w * sep p q ^ (-B))

lemma mvalid (a j) (hp : Measurable P) : MeasurableSet {e | valid a j (P e)} :=
  ((hp.fst.prodMk hp.snd.fst) slab_meas).inter (hp.snd.snd (mband a j))
lemma msep (hp : Measurable P) (hq : Measurable Q) : Measurable fun e => sep (P e) (Q e) := by
  unfold sep distance; fun_prop
lemma mprice (B b) (hp : Measurable P) (hq : Measurable Q) :
    Measurable fun e => price B b (P e) (Q e) := by
  refine (mflag (measurableSet_lt hp.fst hq.fst)).mul ?_
  have := msep hp hq
  fun_prop
lemma price_zero (B b) (h : q.1 ≤ p.1) : price B b p q = 0 := by
  rw [price,no (not_lt.mpr h),zero_mul]
lemma price_eq (B b) (h : p.1 < q.1) : price B b p q = ENNReal.ofReal (b * sep p q ^ (-B)) := by
  rw [price,yes h,one_mul]

namespace Rule
variable (U : Rule)
def offer (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  valid a U.j p ∧ U.score a d μ ω p.1 p.2.1
def load (a d : ℝ) (μ : State) (B : ℝ) (ω : World) (p : Mark) :=
  ∫⁻ q, flag (U.offer a d μ ω q)*price B (weight a U.j) q p ∂N ω
def take (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (p : Mark) :=
  U.offer a d μ ω p ∧ U.load a d μ B ω p ≤ ENNReal.ofReal K
def lost (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (p : Mark) :=
  U.offer a d μ ω p ∧ ENNReal.ofReal K < U.load a d μ B ω p

lemma moffer (a d μ) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | U.offer a d μ (w e) (P e)} :=
  (mvalid a _ hp).inter (U.mscore a d μ hw hp.fst hp.snd.fst)
lemma mload (a d μ B) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => U.load a d μ B (w e) (P e) :=
  mN hw (F := fun e q => flag (U.offer a d μ (w e) q)*price B (weight a U.j) q (P e))
    ((mflag (U.moffer a d μ (hw.comp measurable_fst) measurable_snd)).mul
      (mprice _ _ measurable_snd (hp.comp measurable_fst)))
lemma mtake (a d μ B K) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | U.take a d μ B K (w e) (P e)} :=
  (U.moffer a d μ hw hp).inter (measurableSet_le (U.mload a d μ B hw hp) measurable_const)
lemma mlost (a d μ B K) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | U.lost a d μ B K (w e) (P e)} :=
  (U.moffer a d μ hw hp).inter (measurableSet_lt measurable_const (U.mload a d μ B hw hp))

lemma offer_current (a d μ ω p) : U.offer a d μ (mark a ω p) p ↔ U.offer a d μ ω p :=
  and_congr_right' (U.score_current ..)
lemma offer_before (a d μ ω) (h : p.1 < q.1) :
    U.offer a d μ (mark a ω q) p ↔ U.offer a d μ ω p :=
  and_congr_right' (U.score_before _ _ _ _ _ _ _ h)
lemma load_before (a d μ B ω) (h : p.1 ≤ q.1) :
    U.load a d μ B (mark a ω q) p = U.load a d μ B ω p := by
  rw [load,mark,add_N,lintegral_add_measure,lintegral_dirac,price_zero _ _ h,mul_zero,add_zero,load]
  apply lintegral_congr
  intro r
  rcases lt_or_ge r.1 p.1 with ht|ht
  · rw [flag_eq (U.offer_before a d μ ω (ht.trans_le h))]
  rw [price_zero _ _ ht,mul_zero,mul_zero]
lemma take_current (a d μ B K ω p) : U.take a d μ B K (mark a ω p) p ↔ U.take a d μ B K ω p := by
  rw [take,take,U.offer_current,U.load_before _ _ _ _ _ le_rfl]
lemma take_before (a d μ B K ω) (h : p.1 < q.1) :
    U.take a d μ B K (mark a ω q) p ↔ U.take a d μ B K ω p := by
  rw [take,take,U.offer_before _ _ _ _ h,U.load_before _ _ _ _ _ h.le]
lemma mtake_past (a d μ B K p) : MeasurableSet[flow a p.1] {ω | U.take a d μ B K ω p} :=
  ⟨U.mtake _ _ _ _ _ measurable_id' measurable_const,fun _ _ h => U.take_before _ _ _ _ _ _ h⟩

end Rule
end StableHeat.Selection

