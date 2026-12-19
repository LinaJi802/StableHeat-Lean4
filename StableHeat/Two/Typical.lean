import StableHeat.Two.Future

/-! Almost-everywhere simultaneous continuations and paths after the two insertions. -/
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

structure Typical (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p q : Mark) : Prop where
  ht : p.1 < q.1
  wp : wipe p.1 ω = ω
  wq : wipe q.1 ω = ω
  ho : Ordered (earlier a d μ j ω p q)
  rp : Cut.regularPair (curve a d μ j (mark a ω q) p)
  rq : Cut.regularPair (curve a d μ j (mark a ω p) q)
  runP : ∀ r, 0 ≤ r → curve a d μ j (mark a ω q) p (q.1-p.1+r) =
    evolve a d (earlier a d μ j ω p q) r (future a q.1 ω)
  runQ : ∀ r, 0 ≤ r → curve a d μ j (mark a ω p) q r =
    evolve a d (laterSeed a d μ j ω p q) r (future a q.1 ω)

lemma typical (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d) (μ j) :
    ∀ᵐ p ∂intensity a, valid a j p → ∀ᵐ q ∂intensity a, valid a j q →
      p.1 < q.1 → ∀ᵐ ω ∂base a, Typical a d μ j ω p q := by
  have h := zero_lt_one.trans ha.1
  filter_upwards [ae_alternatives ha hl j (Cut.good ha hd μ)] with p hP hp
  filter_upwards [ae_alternatives ha hl j (hP hp)] with q hQ hq ht
  filter_upwards [wipe_ae a p.1,wipe_ae a q.1,hP hp,hQ hq,future_N a hq.pos.le] with ω wp wq h₁ h₂ he
  have hv {r} (hr : 0 ≤ r) := earlier_run h hl hd.le ht hq h₁.2.1 h₁.2.2 he hr
  have hi := h₂.2.1.1
  have lo := h₂.2.2.1
  rw [mark_comm] at hi lo
  refine ⟨ht,wp,wq,?_,curve_regular h hd.le hp.pos.le h₂.1.2.1 h₂.1.2.2,
    curve_regular h hd.le hq.pos.le hi lo,fun _ hr => hv hr,
    fun _ hr => later_run h hl hd.le ht hq h₁.1 he hr⟩
  have hr := hv (le_refl 0)
  rw [Cut.evolve_zero] at hr
  rw [← hr]
  exact curve_order h hl hd.le hp h₂.1.2.1 h₂.1.2.2 _

namespace Typical
variable (h : Typical a d μ U.j ω p q)
include h

lemma early : wipe p.1 (mark a (mark a ω p) q) = mark a ω q := by
  rw [mark_comm,wipe_current,wipe_insert,ite_eq_right h.ht.ne',h.wp]
lemma late : wipe q.1 (mark a (mark a ω p) q) = mark a ω p := by
  rw [wipe_current,bare _ _ h.ht h.wq]

lemma ends (hq : valid a U.j q) :
    U.finalM a d μ (mark a (mark a ω p) q) p =
      net (evolve a d (earlier a d μ U.j ω p q) (age q) (future a q.1 ω)) := by
  rw [Rule.finalM,h.early,effect,age_eq p q,h.runP _ ((by norm_num : (0:ℝ) ≤ 1/2).trans hq.age.1)]

lemma joint (D₀ : Target) (i) (hp : U.hit a d μ B K D₀ (mark a (mark a ω p) q) p)
    (hq : U.hit a d μ B K D₀ (mark a (mark a ω p) q) q) :
    U.both a d μ B K p q ω ∧ future a q.1 ω ∈
      D₀.need a d p.2.1 q.2.1 (q.1-p.1) (age q) i
        (earlier a d μ U.j ω p q) (laterSeed a d μ U.j ω p q) := by
  refine ⟨(U.both_insert _ _ _ _ _ _ h.ht).mp ⟨hp.1,hq.1⟩,?_⟩
  have hx := hp.2
  have hy := hq.2
  rw [wins,h.early,age_eq p q] at hx
  rw [wins,h.late] at hy
  exact Cut.Target.required (sub_nonneg.mpr h.ht.le) hq.1.1.1.age.1 hx hy h.rp h.rq h.runP h.runQ i

lemma launch (hs : Selected a d μ B K U) (hb : U.both a d μ B K p q ω) :
    Ordered (laterSeed a d μ U.j ω p q) ∧
      net (laterSeed a d μ U.j ω p q) ≤ major a U.H * weight a U.j :=
  hs.launch hb.2.1 (bare _ _ h.ht h.wq)

end Typical
end StableHeat.Selection
