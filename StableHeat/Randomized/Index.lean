import StableHeat.Randomized.Candidates
import Mathlib.MeasureTheory.Function.Floor

/-! A zero-based measurable enumeration in increasing time. Insertion at a later or equal time leaves the index unchanged. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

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


def index (a : ℝ) (j : ℕ) (ω : World) (p : Mark) :=
  ⌊(∫⁻ q, flag (eligible a j q ∧ q.1 < p.1) ∂N ω).toReal⌋₊

lemma mindex (a j) (hw : Measurable w) (hp : Measurable P) :
    Measurable (fun e => index a j (w e) (P e)) :=
  (mN hw (F := fun e q => flag (eligible a j q ∧ q.1 < (P e).1))
    (mflag ((meligible _ _ measurable_snd).inter
      (measurableSet_lt measurable_snd.fst (hp.fst.comp measurable_fst))))).ennreal_toReal.nat_floor

lemma index_insert (a j ω) (ht : p.1 ≤ q.1) :
    index a j (mark a ω q) p = index a j ω p := by
  rw [index,index,add_N,lintegral_add_measure,lintegral_dirac,
    no (fun hx => not_lt.mpr ht hx.2),add_zero]

lemma index_time (a j ω) (ht : p.1 = q.1) :
    index a j ω p = index a j ω q := by rw [index,index,ht]

namespace Candidates
variable (h : Candidates a j ω S)
include h

lemma index_eq (p) : index a j ω p = (S.filter (fun q => q.1 < p.1)).card := by
  have he : (∫⁻ q, flag (eligible a j q ∧ q.1 < p.1) ∂N ω) =
      ∑ _q ∈ S.filter (fun q => q.1 < p.1), (1:ℝ≥0∞) := by
    rw [h.total,Finset.sum_filter]
    · refine Finset.sum_congr rfl fun q hq => ?_
      by_cases ht : q.1 < p.1 <;> simp [flag,h.hit hq,ht]
    intro q hq
    exact of_not_not fun hn => hq (no (fun hu => hn hu.1))
  rw [index,he,Finset.sum_const, nsmul_eq_mul,mul_one,ENNReal.toReal_natCast,Nat.floor_natCast]

lemma index_lt (hp : p ∈ S) (ht : p.1 < q.1) : index a j ω p < index a j ω q := by
  rw [h.index_eq,h.index_eq]
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p,Finset.mem_filter.mpr ⟨hp,ht⟩,?_⟩
  · intro r hr
    obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr,h₁.trans ht⟩
  · simp

lemma index_unique (hp : p ∈ S) (hq : q ∈ S) (he : index a j ω p = index a j ω q) : p = q := by
  rcases lt_trichotomy p.1 q.1 with ht|ht|ht
  · exact absurd he (h.index_lt hp ht).ne
  · exact h.time hp hq ht
  exact absurd he.symm (h.index_lt hq ht).ne

lemma enum : S.image (index a j ω) = Finset.range S.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range,h.index_eq]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨p,hp,by simp⟩)
  rw [Finset.card_range,Finset.card_image_iff.mpr (show InjOn (index a j ω) S from
    fun _ hp _ hq => h.index_unique hp hq)]

end Candidates

end Randomized
end StableHeat.Selection

