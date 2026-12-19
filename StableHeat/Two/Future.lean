import StableHeat.Switch.Null

/-! The common future at the later point and all its past-measurable inputs. -/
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

def earlier (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p q : Mark) : States :=
  (post a d μ (mark a ω (hiPoint a j p)) q,post a d μ (mark a ω (loPoint a j p)) q)
def laterSeed (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p q : Mark) : States :=
  seed a d μ j (mark a ω p) q
def atSecond (a d : ℝ) (μ : State) (j : ℕ) (p q : Mark) (ω : World) :=
  (earlier a d μ j ω p q,laterSeed a d μ j ω p q)
def Rule.both (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (p q : Mark) (ω : World) :=
  U.take a d μ B K ω p ∧ U.take a d μ B K (mark a ω p) q

lemma adding_past (a p t) :
    Measurable[flow a t,flow a t] (fun ω => mark a ω p) := by
  intro A hA
  refine ⟨(madd (intensity a) measurable_id' (measurable_const (a := p))) hA.1,?_⟩
  intro ω q hq
  change mark a (mark a ω q) p ∈ A ↔ mark a ω p ∈ A
  rw [mark_comm]
  exact hA.2 _ _ hq

lemma second_past (a d μ j p q) : Measurable[flow a q.1] (atSecond a d μ j p q) :=
  (((post_past a d μ q).comp (adding_past a (hiPoint a j p) q.1)).prodMk
    ((post_past a d μ q).comp (adding_past a (loPoint a j p) q.1))).prodMk
    ((seed_past a d μ j q).comp (adding_past a p q.1))
lemma Rule.both_past (U : Rule) (a d μ B K) (h : p.1 ≤ q.1) :
    MeasurableSet[flow a q.1] {ω | U.both a d μ B K p q ω} :=
  ((flow a).mono h _ (U.mtake_past a d μ B K p)).inter
    ((adding_past a p q.1) (U.mtake_past a d μ B K q))

lemma bare (a ω) (ht : p.1 < q.1) (hw : wipe q.1 ω = ω) :
    wipe q.1 (mark a ω p) = mark a ω p := by
  rw [wipe_insert,ite_eq_right ht.ne,hw]
lemma Rule.both_insert (U : Rule) (a d μ B K ω) (h : p.1 < q.1) :
    (U.take a d μ B K (mark a (mark a ω p) q) p ∧
      U.take a d μ B K (mark a (mark a ω p) q) q) ↔ U.both a d μ B K p q ω := by
  rw [U.take_before _ _ _ _ _ _ h,U.take_current,U.take_current,both]

lemma same_tail (ht : p.1 ≤ t) (he : N ϖ = recent t (N ω)) :
    N ϖ = recent t (N (mark a ω p)) := by
  rw [mark,add_N,recent_add,ite_eq_right (not_lt.mpr ht),he]

lemma arrive (ha : 0 < a) (hd : 0 ≤ d) (hw : Cut.Good a d μ ω)
    (ht : 0 < q.1) (hz : 0 ≤ q.2.2) (he : N ϖ = recent q.1 (N ω)) :
    Cut.Continuation a d μ (mark a ω q) q.1 (post a d μ ω q) ϖ :=
  (show Cut.Continuation a d μ ω q.1 (Cut.state a d μ q.1 ω) ϖ from
    ⟨ha,ht.le,hw.raw ha hd _,he⟩).jump hw hd ht q.2.1 hz

lemma earlier_run (ha : 0 < a) (hl : Lambda a < 1) (hd : 0 ≤ d)
    (ht : p.1 < q.1) (hq : valid a j q)
    (h₁ : Cut.Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Cut.Good a d μ (mark a ω (loPoint a j p)))
    (he : N ϖ = recent q.1 (N ω)) (hr : 0 ≤ r) :
    curve a d μ j (mark a ω q) p (q.1-p.1+r) = evolve a d (earlier a d μ j ω p q) r ϖ := by
  have hi := arrive ha hd h₁ hq.pos (hq.zpos ha hl).le
    (same_tail (p := hiPoint a j p) ht.le he)
  have lo := arrive ha hd h₂ hq.pos (hq.zpos ha hl).le
    (same_tail (p := loPoint a j p) ht.le he)
  rw [curve,mark_comm a ω q (hiPoint ..),mark_comm a ω q (loPoint ..),
    show p.1+(q.1-p.1+r) = q.1+r by ring]
  exact Prod.ext (hi.state_eq hr) (lo.state_eq hr)

lemma later_run (ha : 0 < a) (hl : Lambda a < 1) (hd : 0 ≤ d)
    (ht : p.1 < q.1) (hq : valid a j q) (hw : Cut.Good a d μ (mark a ω p))
    (he : N ϖ = recent q.1 (N ω)) (hr : 0 ≤ r) :
    curve a d μ j (mark a ω p) q r = evolve a d (laterSeed a d μ j ω p q) r ϖ := by
  obtain ⟨h₁,h₂,_⟩ := hq.size ha hl
  have hi := arrive (q := hiPoint a j q) ha hd hw hq.pos (h₁.le.trans h₂)
    (same_tail ht.le he)
  have lo := arrive (q := loPoint a j q) ha hd hw hq.pos h₁.le (same_tail ht.le he)
  exact Prod.ext (hi.state_eq hr) (lo.state_eq hr)

end StableHeat.Selection
