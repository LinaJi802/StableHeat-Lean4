import StableHeat.Randomized.Preserve

/-! The single-coordinate change is an involution up to null sets. It leaves all counts unchanged except the specified substitution. -/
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
variable {K G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}

lemma replace_count (a j) (hr : mark a (wipe p.1 ω) p = ω) :
    N (replaceOne a j ω p) + Measure.dirac p = N ω + Measure.dirac (mate a j p) := by
  have he : N (wipe p.1 ω) + Measure.dirac p = N ω := (add_N ..).symm.trans (congrArg N hr)
  rw [replaceOne,add_N,add_right_comm,he]

lemma index_replace (a j) (hr : mark a (wipe p.1 ω) p = ω) (hp : eligible a j p)
    (hm : eligible a j (mate a j p)) (q) :
    index a j (replaceOne a j ω p) q = index a j ω q := by
  have he : index a j (replaceOne a j ω p) q = index a j (mark a (wipe p.1 ω) p) q := by
    rw [replaceOne,index,index,add_N,add_N,lintegral_add_measure,lintegral_add_measure,
      lintegral_dirac,lintegral_dirac,and_iff_right hp,and_iff_right hm]
    rfl
  exact he.trans (congrArg (fun w => index a j w q) hr)

lemma replace_twice (ha : 0 < a) (hp : eligible a j p) (hr : mark a (wipe p.1 ω) p = ω) :
    replaceOne a j (replaceOne a j ω p) (mate a j p) = ω := by
  rw [replaceOne,replaceOne,wipe_current,mate_mate ha hp]
  change mark a (wipe p.1 (wipe p.1 ω)) p = ω
  have he := congrArg (wipe p.1) hr
  rw [wipe_current] at he
  rw [he,hr]

lemma replace_mem (ha : 0 < a) (hp : eligible a j p)
    (h : Candidates a j (replaceOne a j ω p) V) : mate a j p ∈ V := by
  have he : N (replaceOne a j ω p) {mate a j p} ≠ 0 := by
    rw [replaceOne,add_N,add_apply,Measure.dirac_apply_of_mem (mem_singleton _)]
    simp
  exact (h.mem _).mpr ⟨mate_eligible ha hp,(at_atom h.simple he).1⟩

theorem turn_involution (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    ∀ᵐ ω ∂base a, turn a j i (turn a j i ω) = ω := by
  have ha' := zero_lt_one.trans ha.1
  filter_upwards [candidates ha j,candidates_restore a j,
    (turn_preserving ha j i).quasiMeasurePreserving.ae (candidates ha j)] with ω hw hr hv
  obtain ⟨S,h⟩ := hw
  obtain ⟨V,hv⟩ := hv
  by_cases ho : occurs a j i ω
  · obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
    have he := hr S h p hp
    have hh := h.hit hp
    have ht := h.turn_eq hp hi
    rw [ht] at hv
    have hm := replace_mem ha' hh hv
    have hk : index a j (replaceOne a j ω p) (mate a j p) = i := by
      rw [index_replace _ _ he hh (mate_eligible ha' hh),index_time _ _ _ (p := mate a j p) (q := p) rfl,hi]
    rw [ht,hv.turn_eq hm hk,replace_twice ha' hh he]
  have he : turn a j i ω = ω := by rw [turn,ite_eq_right ho]
  rw [he,he]

theorem T_involution (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    ∀ᵐ v ∂sample a, T a j i (T a j i v) = v := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (turn_involution ha j i)] with v hv
  exact Prod.ext hv rfl

end Randomized
end StableHeat.Selection

