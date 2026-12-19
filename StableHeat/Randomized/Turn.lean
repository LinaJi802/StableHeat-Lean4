import StableHeat.Randomized.Pick

/-! Changing a single mark at its time rank, leaving the configuration intact if the rank is absent. -/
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

def mate (a : ℝ) (j : ℕ) (p : Mark) : Mark := (p.1,p.2.1,flip a j p.2.2)

lemma mmate (a j) : Measurable (mate a j) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((mflip ..).comp measurable_snd.snd))

lemma mate_eligible (ha : 0 < a) (hp : eligible a j p) : eligible a j (mate a j p) :=
  ⟨hp.1,(flip_pair ha hp.2).1⟩

lemma mate_mate (ha : 0 < a) (hp : eligible a j p) : mate a j (mate a j p) = p := by
  simp only [mate,(flip_pair ha hp.2).2.1]

def replaceOne (a : ℝ) (j : ℕ) (ω : World) (p : Mark) :=
  mark a (wipe p.1 ω) (mate a j p)

lemma mreplaceOne (a j) (hw : Measurable w) (hp : Measurable P) :
    Measurable (fun e => replaceOne a j (w e) (P e)) :=
  madd _ (mwipe hp.fst hw) ((mmate ..).comp hp)

open Classical in
def turn (a : ℝ) (j i : ℕ) (ω : World) :=
  if occurs a j i ω then replaceOne a j ω (pick a j i ω) else ω

lemma mturn (a j i) : Measurable (turn a j i) := by
  classical
  exact Measurable.ite (moccurs _ _ _) (mreplaceOne _ _ measurable_id' (mpick ..)) measurable_id'

lemma Candidates.turn_eq (h : Candidates a j ω S) (hp : p ∈ S) (hi : index a j ω p = i) :
    turn a j i ω = replaceOne a j ω p := by
  rw [turn,ite_eq_left ((h.occurs_iff _).mpr ⟨p,hp,hi⟩),h.pick_eq hp hi]

lemma Candidates.turn_absent (h : Candidates a j ω S) (hi : S.card ≤ i) :
    turn a j i ω = ω := by
  rw [turn,ite_eq_right (mt (h.occurs_lt i).mp (not_lt.mpr hi))]

lemma pick_integral (ha : a ∈ Ioo (1:ℝ) 2) (j i) (hm : Measurable (uncurry X)) :
    (∫⁻ ω in {ω | occurs a j i ω}, X ω (pick a j i ω) ∂base a) =
      ∫⁻ p, ∫⁻ ω, flag (atRank a j i ω p) * X (mark a ω p) p ∂base a ∂intensity a := by
  rw [← flag_set _ (moccurs ..)]
  have he := counts_eq a (X := fun ω p => flag (atRank a j i ω p)*X ω p)
    ((mflag (matRank _ _ _ measurable_fst measurable_snd)).mul hm)
  simp only [atRank_current] at he
  refine Eq.trans ?_ he
  refine lintegral_congr_ae ?_
  filter_upwards [candidates ha j] with ω hw
  obtain ⟨S,h⟩ := hw
  exact (h.collect_pick i (X ω)).symm

end Randomized
end StableHeat.Selection

