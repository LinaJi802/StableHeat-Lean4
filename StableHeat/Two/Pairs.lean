import StableHeat.Two.Charge

/-! The ordered off-diagonal term by applying the insertion identity twice. -/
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

namespace Rule
variable (U : Rule)
def duet (a d : ℝ) (μ : State) (B K : ℝ) (D₀ : Target) (ω : World) (p q : Mark) :=
  flag (p.1 < q.1 ∧ U.hit a d μ B K D₀ ω p ∧ U.hit a d μ B K D₀ ω q)
def pairBill (a d : ℝ) (μ : State) (B K : ℝ) (D₀ : Target) (ω : World) (p q : Mark) :=
  flag (U.take a d μ B K ω p ∧ U.take a d μ B K ω q) *
    (unitPrice D₀ a U p q * ENNReal.ofReal (U.finalM a d μ ω p))
lemma mduet (a d μ B K D₀) : jointM (U.duet a d μ B K D₀) :=
  mflag ((measurableSet_lt measurable_fst.snd.fst measurable_snd.fst).inter
    ((U.mhit _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd).inter
      (U.mhit _ _ _ _ _ _ measurable_fst.fst measurable_snd)))
lemma mpairBill (a d μ B K D₀) : jointM (U.pairBill a d μ B K D₀) :=
  (mflag ((U.mtake _ _ _ _ _ measurable_fst.fst measurable_fst.snd).inter
    (U.mtake _ _ _ _ _ measurable_fst.fst measurable_snd))).mul
    ((measurable_const.mul (mprice _ _ measurable_fst.snd measurable_snd)).mul
      (U.mfinalM _ _ _ measurable_fst.fst measurable_fst.snd).ennreal_ofReal)
lemma duet_zero (a d μ B K D₀ ω p) : U.duet a d μ B K D₀ ω p p = 0 :=
  no (fun h => lt_irrefl _ h.1)
lemma bill_zero (a d μ B K D₀ ω p) : U.pairBill a d μ B K D₀ ω p p = 0 := by
  rw [pairBill,unitPrice,price_zero _ _ le_rfl,mul_zero,zero_mul,mul_zero]
lemma duet_requires (h : U.duet a d μ B K D₀ ω p q ≠ 0) :
    p.1 < q.1 ∧ U.hit a d μ B K D₀ ω p ∧ U.hit a d μ B K D₀ ω q :=
  of_not_not (fun hn => h (no hn))
end Rule

namespace Typical
variable (h : Typical a d μ U.j ω p q)
include h

lemma charge_left (B K D₀ i) :
    U.duet a d μ B K D₀ (mark a (mark a ω p) q) p q ≤
      restrictedValue a d μ U B K p q (needValue D₀ a d p q i) ω := by
  rcases eq_or_ne (U.duet a d μ B K D₀ (mark a (mark a ω p) q) p q) 0 with he|he
  · rw [he]; exact zero_le
  obtain ⟨_,hp,hq⟩ := U.duet_requires he
  obtain ⟨h₁,h₂⟩ := h.joint D₀ i hp hq
  rw [restrictedValue,yes h₁,one_mul,needValue,atSecond]
  exact (flag_le _).trans_eq (yes h₂).symm

lemma charge_right (hq : valid a U.j q) (B K D₀) :
    restrictedValue a d μ U B K p q (payValue D₀ a d U p q) ω =
      U.pairBill a d μ B K D₀ (mark a (mark a ω p) q) p q := by
  rw [restrictedValue,Rule.pairBill,flag_eq (U.both_insert _ _ _ _ _ _ h.ht),h.ends hq]
  rfl
end Typical

lemma charged_pairs (hs : Selected a d μ B K U) (D₀ : Target) :
    pairs a (U.duet a d μ B K D₀) ≤ pairs a (U.pairBill a d μ B K D₀) := by
  rw [pairs_eq _ (U.mduet ..) (U.duet_zero a d μ B K D₀),pairs_eq _ (U.mpairBill ..) (U.bill_zero a d μ B K D₀)]
  refine lintegral_mono_ae ?_
  filter_upwards [typical hs.ha hs.hl hs.hd.1 μ U.j] with p hp
  by_cases hv : valid a U.j p
  · refine lintegral_mono_ae ?_
    filter_upwards [hp hv] with q hq
    by_cases hc : valid a U.j q ∧ p.1 < q.1
    · obtain ⟨i,hr,hr'⟩ := hv.shell hc.1 hc.2
      have h := hq hc.1 hc.2
      refine (lintegral_mono_ae (h.mono fun ω hw => hw.charge_left B K D₀ i)).trans ?_
      exact (charge_back hs hc.2 hc.1 h D₀ hr hr').trans_eq
        (lintegral_congr_ae (h.mono fun _ hw => hw.charge_right hc.1 B K D₀))
    refine lintegral_mono fun ω => ?_
    rw [Rule.duet,no (fun he => hc ⟨he.2.2.1.1.1,he.1⟩)]
    exact zero_le
  refine lintegral_mono fun q => lintegral_mono fun ω => ?_
  rw [Rule.duet,no (fun he => hv he.2.1.1.1.1)]
  exact zero_le

end StableHeat.Selection
