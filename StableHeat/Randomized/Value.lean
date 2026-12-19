import StableHeat.Randomized.Many
import StableHeat.Switch.Curve

/-! The mass gained at an accepted candidate and the total gain on an individual configuration. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


abbrev Outcome := World × Coins

def totalMass (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (v : Outcome) :=
  ∫⁻ p, flag (accepted U a d μ B K v.1 v.2 p)*ENNReal.ofReal (U.massAt a d μ v.1 p) ∂N v.1

def value (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (v : Outcome) :=
  (totalMass U a d μ B K v).toReal

lemma mtotalMass (U a d μ B K) : Measurable (totalMass U a d μ B K) :=
  mN measurable_fst (F := fun v : Outcome => fun p =>
    flag (accepted U a d μ B K v.1 v.2 p)*ENNReal.ofReal (U.massAt a d μ v.1 p))
    ((mflag (maccepted _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)).mul
      (U.mmassAt _ _ _ measurable_fst.fst measurable_snd).ennreal_ofReal)

lemma totalMass_eq (h : Candidates a U.j ω S) (d μ B K u) :
    totalMass U a d μ B K (ω,u) =
      ∑ p ∈ selected U a d μ B K ω u S, ENNReal.ofReal (U.massAt a d μ ω p) := by
  simp only [totalMass]
  rw [h.total (fun _ hb => flag_support hb (fun hx => (accepted_offer hx).1)),
    selected,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : accepted U a d μ B K ω u p <;> simp [hp,flag]

structure Conditions (a d B K : ℝ) (U : Rule) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hl : Lambda a < 1
  hB : 1 < B
  hK : 0 < K
  hd : d ∈ Ioc 0 (small a (relax U.H) * weight a U.j)

namespace Conditions
variable (h : Conditions a d B K U)
include h

lemma gain (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (hp : accepted U a d μ B K ω u p) :
    U.massAt a d μ ω p = SPDE.Dynkin.root a (pre a d μ (wipe p.1 ω) p) *
      (high a U.j p.2.2 - low a U.j p.2.2) ∧
    U.massAt a d μ ω p ∈ Icc (lowerJump a (relax U.H) * weight a U.j)
      (major a (relax U.H) * weight a U.j) := by
  obtain ⟨hv,hs⟩ := chance_pos (offer_pos hu (accepted_offer hp))
  have he := injection_bounds h.ha h.hd (pre_nn ..) hs.1.1 hv.2
  exact ⟨he.1,he.2.1⟩

lemma gain_pos (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (hp : accepted U a d μ B K ω u p) :
    0 < U.massAt a d μ ω p :=
  (mul_pos (lowerJump_pos (zero_lt_one.trans h.ha.1) _) (weight_pos ..)).trans_le
    (h.gain hu hp).2.1

lemma value_eq (hc : Candidates a U.j ω S) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (μ) :
    value U a d μ B K (ω,u) = ∑ p ∈ selected U a d μ B K ω u S, U.massAt a d μ ω p := by
  rw [value,totalMass_eq hc,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ hp =>
    ENNReal.toReal_ofReal (h.gain_pos hu (mem_selected.mp hp).2).le

lemma path_bound (hc : Candidates a U.j ω S) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (μ) :
    totalMass U a d μ B K (ω,u) ≤ ENNReal.ofReal (major a (relax U.H)*(K+1)) := by
  have hn := (hc.packed d μ B K u).total ⟨(weight_pos ..).le,weight_le h.ha _⟩
    (zero_le_one.trans h.hB.le) h.hK.le
  rw [totalMass_eq hc]
  refine le_trans (Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (major a (relax U.H)*weight a U.j)) fun _ hp =>
    ENNReal.ofReal_le_ofReal (h.gain hu (mem_selected.mp hp).2).2.2) ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn (major_pos ..).le)

lemma ball (hc : Candidates a U.j ω S) (hp : p ∈ selected U a d μ B K ω u S) (hr : 0 < r) :
    (near (selected U a d μ B K ω u S) p r).card * weight a U.j ≤ K*(2*r)^B :=
  (hc.packed _ _ _ _ _).ball (weight_pos ..).le (zero_le_one.trans h.hB.le) h.hK.le hp hr

end Conditions

end Randomized
end StableHeat.Selection

