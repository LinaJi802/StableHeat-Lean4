import checks.SeenOffers

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


variable {F : World → Coins → Mark → Prop}

def runningCost (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (ω : World) (u : Coins) (p : Mark) :=
  ∫⁻ q, flag (Randomized.offer U a d μ ω u q) * price B (weight a U.j) p q ∂N ω

lemma running_meas (U a d μ B) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    Measurable fun e => runningCost U a d μ B (w e) (g₀ e) (P e) :=
  mN hw (F := fun e q => flag (Randomized.offer U a d μ (w e) (g₀ e) q) * price B (weight a U.j) (P e) q)
    ((mflag (moffer _ _ _ _ (hw.comp measurable_fst) (hu.comp measurable_fst) measurable_snd)).mul
      (mprice _ _ (hp.comp measurable_fst) measurable_snd))

lemma running_sum (hc : Candidates a U.j ω S) (d μ B u p) :
    runningCost U a d μ B ω u p = ∑ q ∈ S,
      flag (Randomized.offer U a d μ ω u q) * price B (weight a U.j) p q :=
  hc.total fun _ h => flag_support h fun he => he.1

def weightedPair (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (F : World → Coins → Mark → Prop)
    (ω : World) (p q : Mark) :=
  chanceOf F ω p * (ENNReal.ofReal (chance U a d μ ω q) * price B (weight a U.j) p q)

def weightedFee (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (F : World → Coins → Mark → Prop) :=
  ∫⁻ v, ∫⁻ p, flag (F v.1 v.2 p) * runningCost U a d μ B v.1 v.2 p ∂N v.1 ∂sample a

namespace Seen
variable (h : Seen U a d μ F)
include h

lemma joint (B) : jointM (weightedPair U a d μ B F) :=
  (h.chance_meas.comp measurable_fst).mul
    ((mchance U _ _ _ measurable_fst.fst measurable_snd).ennreal_ofReal.mul
      (mprice _ _ measurable_fst.snd measurable_snd))

lemma integrate_next (hl : Lambda a < 1) (hc : Candidates a U.j ω S) (hp : p ∈ S)
    (hq : q ∈ S) (ht : p.1 < q.1) :
    (∫⁻ u, flag (F ω u p) * flag (Randomized.offer U a d μ ω u q) ∂coins) =
    chanceOf F ω p * ENNReal.ofReal (chance U a d μ ω q) := by
  have hm := h.event (measurable_const (a := ω)) measurable_id'
    (measurable_const (a := p))
  simp_rw [← flag_and]
  rw [flag_integral _ (I := fun u => F ω u p ∧ Randomized.offer U a d μ ω u q)
    (hm.inter (moffer U a d μ measurable_const measurable_id' measurable_const)),chanceOf,
    flag_integral _ (I := fun u => F ω u p) hm]
  simp only [Randomized.offer,and_iff_right (hc.hit hq)]
  exact future_coin hm (h.reveal ω · p) (hc.index_lt hp ht)
    (Randomized.chance_le hl ..)

lemma average_pair (hl : Lambda a < 1) (hc : Candidates a U.j ω S)
    (hp : p ∈ S) (hq : q ∈ S) (B) :
    (∫⁻ u, flag (F ω u p) * (flag (Randomized.offer U a d μ ω u q) *
      price B (weight a U.j) p q) ∂coins) = weightedPair U a d μ B F ω p q := by
  rcases le_or_gt q.1 p.1 with ht|ht
  · simp [weightedPair,price_zero _ _ ht]
  unfold weightedPair
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const' _ _ (price_finite _ _ _ _),h.integrate_next hl hc hp hq ht]

end Seen

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.running_sum
#print axioms StableHeat.Selection.Randomized.Seen.joint
#print axioms StableHeat.Selection.Randomized.Seen.integrate_next
#print axioms StableHeat.Selection.Randomized.Seen.average_pair

