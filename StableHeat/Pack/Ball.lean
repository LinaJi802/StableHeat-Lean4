import StableHeat.Pack.Roster

/-! The packing estimate by testing the last point of a parabolic ball. -/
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

variable {S V : Finset Mark}


lemma sep_pos (ht : p.1 < q.1) : 0 < sep p q := distance_pos (sub_pos.mpr ht) _
lemma sep_nn (p q) : 0 ≤ sep p q := distance_nn ..
lemma sep_le (hR : 0 ≤ R) : sep p q ≤ R ↔ |q.1-p.1| ≤ R^2 ∧ |q.2.1-p.2.1| ≤ R := by
  rw [sep,distance,max_le_iff,Real.sqrt_le_iff]
  tauto

lemma sep_two {u : Mark} (hR : 0 < R) (hq : sep p q ≤ R) (hu : sep p u ≤ R) :
    sep q u ≤ 2*R := by
  obtain ⟨h₁,h₂⟩ := (sep_le hR.le).mp hq
  obtain ⟨h₃,h₄⟩ := (sep_le hR.le).mp hu
  rw [sep_le (by positivity)]
  constructor
  · rw [← sub_sub_sub_cancel_right u.1 q.1 p.1]
    refine (abs_sub ..).trans ?_; nlinarith
  rw [← sub_sub_sub_cancel_right u.2.1 q.2.1 p.2.1]
  exact (abs_sub ..).trans (by linarith)

lemma box_sep (hp : p.1 ∈ Icc (1:ℝ) 2 ∧ |p.2.1| ≤ 1/4)
    (hq : q.1 ∈ Icc (1:ℝ) 2 ∧ |q.2.1| ≤ 1/4) : sep p q ≤ 1 := by
  rw [sep_le zero_le_one]
  have h₁ : p.1 ∈ Icc (1:ℝ) 2 := hp.1
  have h₂ : q.1 ∈ Icc (1:ℝ) 2 := hq.1
  have h₃ : |p.2.1| ≤ 1/4 := hp.2
  have h₄ : |q.2.1| ≤ 1/4 := hq.2
  exact ⟨abs_le.mpr ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩,
    (abs_sub ..).trans (by linarith)⟩

def near (S : Finset Mark) (p : Mark) (R : ℝ) := S.filter (fun q => p.1 < q.1 ∧ sep p q ≤ R)
lemma mem_near : q ∈ near S p R ↔ q ∈ S ∧ p.1 < q.1 ∧ sep p q ≤ R := Finset.mem_filter

namespace Packed
variable (h : Packed B K b S)
include h
lemma earlier (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K) (hp : p ∈ S) (hR : 0 < R)
    (hv : ∀ q ∈ V, q ∈ S ∧ q.1 < p.1 ∧ sep q p ≤ R) :
    V.card*b ≤ K*R^B := by
  have he : (∑ _q ∈ V, ENNReal.ofReal (b*R^(-B))) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ (h.limit p hp)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := fun q => price B b q p)
      (show V ⊆ S from fun q hq => (hv q hq).1))
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨_,ht,hs⟩ := hv q hq
    rw [price_eq _ _ ht]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (sep_pos ht) hs (neg_nonpos.mpr hB)) hb)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_le_ofReal_iff hK,
    ← mul_assoc,rpow_neg hR.le,← div_eq_mul_inv,div_le_iff₀ (rpow_pos_of_pos hR _)] at he
  exact he

lemma ball (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K) (hp : p ∈ S) (hR : 0 < R) :
    (near S p R).card*b ≤ K*(2*R)^B := by
  let A := near S p R
  rcases A.eq_empty_or_nonempty with he|he
  · change A.card*b ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨q,hq,hl⟩ := A.exists_max_image Prod.fst he
  obtain ⟨hq',ht,hs⟩ := mem_near.mp hq
  have hn : p ∉ A := fun hx => lt_irrefl p.1 (mem_near.mp hx).2.1
  let V := insert p (A.erase q)
  have hc : V.card = A.card := by
    rw [show V = insert p (A.erase q) from rfl,Finset.card_insert_of_notMem (fun hm =>
      hn (Finset.mem_of_mem_erase hm)),Finset.card_erase_add_one hq]
  change A.card*b ≤ _
  rw [← hc]
  refine h.earlier hb hB hK hq' (by positivity) ?_
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact ⟨hp,ht,by linarith⟩
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hu',_,hv⟩ := mem_near.mp hu
  exact ⟨hu',lt_of_le_of_ne (hl _ hu) (fun e => hne (h.time _ hu' _ hq' e)),sep_two hR hv hs⟩

end Packed
end StableHeat.Selection

