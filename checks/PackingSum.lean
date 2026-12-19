import checks.OrderedPairs

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

variable (h : Candidates a U.j ω S)
include h

lemma sum_selected {F : Mark → ℝ≥0∞}
    (hf : ∀ p, F p ≠ 0 → accepted U a d μ B K ω c p) :
    (∫⁻ p, F p ∂N ω) = ∑ p ∈ selected U a d μ B K ω c S, F p := by
  rw [h.total (fun p hp => (accepted_offer (hf p hp)).1),selected,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : accepted U a d μ B K ω c p
  · exact (ite_eq_left hp).symm
  have he : F p = 0 := by_contra fun hn => hp (hf p hn)
  rw [ite_eq_right hp,he]

lemma sum_selected_pairs {Y : World → Mark → Mark → ℝ≥0∞}
    (hf : ∀ p q, Y ω p q ≠ 0 → accepted U a d μ B K ω c p ∧ accepted U a d μ B K ω c q) :
    sumPairs Y ω =
      ∑ p ∈ selected U a d μ B K ω c S, ∑ q ∈ selected U a d μ B K ω c S, Y ω p q := by
  unfold sumPairs
  refine (sum_selected h (F := fun p => ∫⁻ q, Y ω p q ∂N ω)
    (d := d) (μ := μ) (B := B) (K := K) (c := c) ?_).trans ?_
  · intro p he
    by_contra hn
    exact he ((lintegral_congr fun q => show Y ω p q = 0 from
      Classical.byContradiction fun hq => hn (hf _ _ hq).1).trans (lintegral_zero ..))
  exact Finset.sum_congr rfl fun p _ => sum_selected h (fun q hq => (hf p q hq).2)

/-- Sum over all later partners before taking the expectation. The geometric
series converges by `H.power < B`. Its terms are K (2r)^B (r/2)^(-H.power). -/
lemma packed_sum (hs : Setup a d μ B K H U) (c) :
    sumPairs (claim U a d μ B K H c) ω ≤ ENNReal.ofReal (off a B K H (relax U.H)) *
      terminalSum U a d μ B K (ω,c) := by
  have he : ∀ p q, claim U a d μ B K H c ω p q ≠ 0 →
      accepted U a d μ B K ω c p ∧ accepted U a d μ B K ω c q := by
    intro p q hn
    by_contra he
    exact hn (by rw [claim,no he,zero_mul,mul_zero])
  have hp : ∀ p, pay U a d μ B K c ω p ≠ 0 → accepted U a d μ B K ω c p :=
    fun _ hn => flag_support hn id
  change _ ≤ _ * ∫⁻ p, pay U a d μ B K c ω p ∂N ω
  rw [sum_selected_pairs h he,sum_selected h hp,Finset.mul_sum]
  refine Finset.sum_le_sum fun p h₁ => ?_
  have hi := (h.packed d μ B K c).future (Selection.weight_pos ..).le
    H.power_pos.le hs.power hs.hK.le h₁
  rw [pay,yes (mem_selected.mp h₁).2,one_mul,off,ENNReal.ofReal_mul (pairRate_pos ..).le]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hi
    (ENNReal.ofReal (pairRate H a (relax U.H)))) (ENNReal.ofReal (earned a d μ U.j ω p)))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun q h₂ => by
    rw [claim,yes ⟨(mem_selected.mp h₁).2,(mem_selected.mp h₂).2⟩,one_mul]

omit h in
theorem off_diagonal (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    pairs a (bothHit U a d μ B K H c) ≤
      ENNReal.ofReal (off a B K H (relax U.H)) * counts a (pay U a d μ B K c) := by
  refine (charge_pairs hs hc).trans ?_
  rw [counts,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [candidates hs.ha U.j] with ω hw
  obtain ⟨S,hS⟩ := hw
  exact packed_sum hS hs c

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.sum_selected_pairs
#print axioms StableHeat.Cut.Concentration.packed_sum
#print axioms StableHeat.Cut.Concentration.off_diagonal

