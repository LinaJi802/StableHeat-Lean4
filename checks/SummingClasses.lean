import checks.IntegrateFirstRank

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

def series (B : ℝ) (H : Target) := ∑' l : ℕ, (grid l)^(B-H.power)

def pairsFactor (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  2 * (rowConstant a B K H D * series B H)

def secondBound (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  (highRate H + pairsFactor a B K H D) * (major a (relax D) * (K+1))

lemma series_nn (B H) : 0 ≤ series B H :=
  tsum_nonneg fun l => rpow_nonneg (grid_pos l).le _

lemma pairs_nn (a B) (hk : 0 < K) (H D) : 0 ≤ pairsFactor a B K H D :=
  mul_nonneg zero_le_two (mul_nonneg (rowConstant_pos _ _ hk ..).le (series_nn B H))

lemma secondBound_pos (a B) (hk : 0 < K) (H D) : 0 < secondBound a B K H D :=
  mul_pos (add_pos_of_pos_of_nonneg (highRate_pos H) (pairs_nn a B hk H D))
    (mul_pos (major_pos ..) (add_pos hk one_pos))

variable (hs : Setup a d μ B K H U)
include hs

theorem sum_classes (i) :
    jointSum U a d μ B K H i ≤ ENNReal.ofReal (rowConstant a B K H U.H * series B H) *
      ∫⁻ o, ENNReal.ofReal (finished U a d μ B K i o) ∂sample a := by
  refine (tsum_le_tsum (one_dyadic_row hs i)).trans_eq ?_
  have hp := (rowConstant_pos a B hs.hK H U.H).le
  rw [ENNReal.tsum_mul_right,series,ENNReal.ofReal_mul hp,
    ENNReal.ofReal_tsum_of_nonneg (fun l => rpow_nonneg (grid_pos l).le _) (grid_power (sub_pos.mpr hs.power))]
  simp only [ENNReal.ofReal_mul hp,ENNReal.tsum_mul_left]

theorem all_pairs :
    2 * (∑' i, jointSum U a d μ B K H i) ≤
      ENNReal.ofReal (pairsFactor a B K H U.H) * ∫⁻ o, terminalSum U a d μ B K o ∂sample a := by
  rw [pairsFactor,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc,
    terminal_by_rank hs.ha,← ENNReal.tsum_mul_left (a := ENNReal.ofReal (rowConstant a B K H U.H * series B H))]
  exact mul_le_mul_right (tsum_le_tsum (sum_classes hs)) _

theorem ranked_second :
    let S := countS U a d μ B K H
    let P := sample a
    let R := ENNReal.ofReal (pairsFactor a B K H U.H)
    (∫⁻ o, S o ^ 2 ∂P) ≤ (∫⁻ o, S o ∂P) + R * (∫⁻ o, terminalSum U a d μ B K o ∂P) ∧
    (∫⁻ o, S o ∂P) + R * (∫⁻ o, terminalSum U a d μ B K o ∂P) =
      (∫⁻ o, S o ∂P) + R * (∫⁻ o, totalMass U a d μ B K o ∂P) ∧
    (∫⁻ o, S o ∂P) + R * (∫⁻ o, totalMass U a d μ B K o ∂P) ≤
      ENNReal.ofReal (secondBound a B K H U.H) := by
  dsimp only
  refine ⟨(square_tonelli hs).trans_le (add_le_add le_rfl (all_pairs hs)),by rw [paid_sum hs],?_⟩
  have hu := (highRate_pos H).le
  have hv := pairs_nn a B hs.hK H U.H
  refine (add_le_add (first_by_rank hs).2 le_rfl).trans ?_
  rw [← add_mul,secondBound,ENNReal.ofReal_mul (add_nonneg hu hv),ENNReal.ofReal_add hu hv]
  exact mul_le_mul_right (total_bounds hs le_rfl).2 _

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.pairs_nn
#print axioms StableHeat.Cut.Ranked.secondBound_pos
#print axioms StableHeat.Cut.Ranked.sum_classes
#print axioms StableHeat.Cut.Ranked.all_pairs
#print axioms StableHeat.Cut.Ranked.ranked_second

