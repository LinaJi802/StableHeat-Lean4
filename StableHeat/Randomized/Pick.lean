import StableHeat.Randomized.Restore

/-! Measurable extraction of the unique point at a given time rank, with an explicit absence event. -/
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


def atRank (a : ℝ) (j i : ℕ) (ω : World) (p : Mark) :=
  eligible a j p ∧ index a j ω p = i

lemma matRank (a j i) (hw : Measurable w) (hp : Measurable P) :
    MeasurableSet {e | atRank a j i (w e) (P e)} :=
  (meligible _ _ hp).inter ((mindex _ _ hw hp) (measurableSet_singleton i))

lemma atRank_current (a j i ω p) :
    atRank a j i (mark a ω p) p ↔ atRank a j i ω p := by
  rw [atRank,atRank,index_insert _ _ _ le_rfl]

def collect (a : ℝ) (j i : ℕ) (ω : World) (F : Mark → ℝ≥0∞) :=
  ∫⁻ p, flag (atRank a j i ω p) * F p ∂N ω

lemma mcollect (a j i) {F : Mark → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun ω => collect a j i ω F) :=
  mN measurable_id' (F := fun ω p => flag (atRank a j i ω p)*F p)
    ((mflag (matRank _ _ _ measurable_fst measurable_snd)).mul (hf.comp measurable_snd))

def occurs (a : ℝ) (j i : ℕ) (ω : World) := collect a j i ω (fun _ => 1) ≠ 0
lemma moccurs (a j i) : MeasurableSet {ω | occurs a j i ω} :=
  ((mcollect a j i measurable_const) (measurableSet_singleton 0)).compl

def coord (a : ℝ) (j i : ℕ) (ω : World) (f : Mark → ℝ) :=
  (collect a j i ω (fun p => ENNReal.ofReal (f p))).toReal -
  (collect a j i ω (fun p => ENNReal.ofReal (-f p))).toReal

lemma mcoord (a j i) {f : Mark → ℝ} (hf : Measurable f) :
    Measurable (fun ω => coord a j i ω f) :=
  (mcollect a j i hf.ennreal_ofReal).ennreal_toReal.sub
    (mcollect a j i hf.neg.ennreal_ofReal).ennreal_toReal

def pick (a : ℝ) (j i : ℕ) (ω : World) : Mark :=
  (coord a j i ω Prod.fst,coord a j i ω (fun p => p.2.1),coord a j i ω (fun p => p.2.2))

lemma mpick (a j i) : Measurable (pick a j i) :=
  (mcoord a j i measurable_fst).prodMk
    ((mcoord a j i measurable_snd.fst).prodMk (mcoord a j i measurable_snd.snd))

namespace Candidates
variable (h : Candidates a j ω S)
include h

lemma collect_sum (i F) :
    collect a j i ω F = ∑ p ∈ S, flag (atRank a j i ω p)*F p :=
  h.total fun _ hp => flag_support hp fun he => he.1

lemma collect_eq (hp : p ∈ S) (hi : index a j ω p = i) (F) :
    collect a j i ω F = F p := by
  rw [h.collect_sum,Finset.sum_eq_single_of_mem p hp,yes (show atRank a j i ω p from
    ⟨h.hit hp,hi⟩),one_mul]
  intro q hq hn
  rw [no (fun hq' : atRank a j i ω q => hn (h.index_unique hq hp (hq'.2.trans hi.symm))),zero_mul]

lemma absent (hi : ¬∃ p ∈ S, index a j ω p = i) (F) : collect a j i ω F = 0 := by
  rw [h.collect_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [no (fun he : atRank a j i ω q => hi ⟨q,hq,he.2⟩),zero_mul]

lemma occurs_iff (i) : occurs a j i ω ↔ ∃ p ∈ S, index a j ω p = i := by
  constructor
  · exact fun ho => of_not_not fun hn => ho (h.absent hn _)
  rintro ⟨p,hp,hi⟩
  rw [occurs,h.collect_eq hp hi]
  exact one_ne_zero

lemma occurs_lt (i) : occurs a j i ω ↔ i < S.card := by
  rw [h.occurs_iff,← Finset.mem_image, h.enum,Finset.mem_range]

lemma coord_eq (hp : p ∈ S) (hi : index a j ω p = i) (f) : coord a j i ω f = f p := by
  rw [coord,h.collect_eq hp hi,h.collect_eq hp hi]
  rcases le_total 0 (f p) with he|he
  · rw [ENNReal.toReal_ofReal he,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr he)]
    simp
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr he),ENNReal.ofReal_of_nonpos he]
  simp

lemma pick_eq (hp : p ∈ S) (hi : index a j ω p = i) : pick a j i ω = p := by
  simp only [pick,h.coord_eq hp hi]

lemma collect_pick (i F) :
    collect a j i ω F = flag (occurs a j i ω) * F (pick a j i ω) := by
  by_cases ho : occurs a j i ω
  · obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
    rw [yes ho,one_mul,h.pick_eq hp hi,h.collect_eq hp hi]
  rw [no ho,zero_mul,h.absent (mt (h.occurs_iff i).mpr ho)]

end Candidates

end Randomized
end StableHeat.Selection

