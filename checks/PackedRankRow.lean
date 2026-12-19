import checks.SelectedNearRank

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

def rowWeight (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i l k : ℕ) (o : Outcome) :=
  (pairEvent U a d μ B K i k l).indicator (fun _ => Selection.weight a U.j) o

def rowTotal (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (i l : ℕ) (o : Outcome) :=
  ∑' k, rowWeight U a d μ B K i l k o

lemma row_meas (U a d μ B K i l k) :
    Measurable (rowWeight U a d μ B K i l k) :=
  measurable_const.indicator (class_meas ..)

lemma total_meas (U a d μ B K i l) :
    Measurable (rowTotal U a d μ B K i l) :=
  Measurable.tsum (fun k => row_meas U a d μ B K i l k)

lemma row_nn (U a d μ B K i l k o) : 0 ≤ rowWeight U a d μ B K i l k o :=
  Set.indicator_nonneg (fun _ _ => (Selection.weight_pos ..).le) _

variable (hs : Setup a d μ B K H U)
include hs

lemma row_bound (i l) (h : Candidates a U.j o.1 S) (t : Finset ℕ) :
    ∑ k ∈ t, rowWeight U a d μ B K i l k o ≤ K*(4:ℝ)^B*(grid l)^B := by
  classical
  let f := fun k => o ∈ pairEvent U a d μ B K i k l
  let v := t.filter f
  let b := near (selected U a d μ B K o.1 o.2 S) (slot a U.j i o) (2*grid l)
  have he : (∑ k ∈ t, rowWeight U a d μ B K i l k o) =
      v.card * Selection.weight a U.j := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    unfold v
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by
      by_cases hk : f k
      · rw [ite_eq_left hk,rowWeight,indicator_of_mem hk]
      rw [ite_eq_right hk,rowWeight,indicator_of_notMem hk]
  rw [he]
  have hh : ∀ k ∈ v, f k := fun _ hk => (Finset.mem_filter.mp hk).2
  by_cases hn : v.Nonempty
  · obtain ⟨k,hk⟩ := hn
    have hp := (selected_near h (hh k hk)).1
    have hc : v.card ≤ b.card := Finset.card_le_card_of_injOn (fun n => slot a U.j n o)
      (fun n hn => (selected_near h (hh n hn)).2)
      (fun m hm n hn => slot_injective h (hh m hm).2.1 (hh n hn).2.1)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Selection.weight_pos ..).le).trans
      ((hs.toConditions.ball h hp (mul_pos zero_lt_two (grid_pos l))).trans_eq ?_)
    rw [show (2:ℝ)*(2*grid l) = 4*grid l by ring,mul_rpow (by norm_num) (grid_pos l).le,mul_assoc]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero,zero_mul]
  exact mul_nonneg (mul_nonneg hs.hK.le (rpow_nonneg (by norm_num) _)) (rpow_nonneg (grid_pos l).le _)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.row_meas
#print axioms StableHeat.Cut.Ranked.total_meas
#print axioms StableHeat.Cut.Ranked.row_nn
#print axioms StableHeat.Cut.Ranked.row_bound

