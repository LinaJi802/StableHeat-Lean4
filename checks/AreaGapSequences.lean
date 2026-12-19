import checks.CauchySubsequence
import checks.RowsAgainstLimit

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

variable {D₀ : ℕ → ℝ}

theorem no_cauchy_sequence (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hd : ∀ n, 0 < D₀ n) (ht : Tendsto D₀ atTop (𝓝 0)) :
    ¬probCauchy (base a) (fun n => Area.cutoff a μ (D₀ n)) := by
  intro hh
  obtain ⟨φ,hφ,Z,hZ⟩ := cauchy_subsequence hh (fun _ => Area.mcutoff ..)
  exact no_limit_by_rows ha hl hμ (fun n => hd (φ n)) (ht.comp hφ) Z hZ

theorem separated_subsequences (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hd : ∀ n, 0 < D₀ n) (ht : Tendsto D₀ atTop (𝓝 0)) :
    ∃ ξ > 0, ∃ ψ φ : ℕ → ℕ, StrictMono ψ ∧ StrictMono φ ∧
      ∀ n, ξ < (base a).real (Area.apart a μ (D₀ (ψ n)) (D₀ (φ n)) ξ) := by
  have hh := no_cauchy_sequence ha hl hμ hd ht
  unfold probCauchy at hh
  push Not at hh
  obtain ⟨ε,hε,η,hη,h⟩ := hh
  choose f hf g hg hu using h
  let ξ := min ε (η/2)
  have ht₁ : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have ht₂ : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  obtain ⟨u,hu',hf'⟩ := strictMono_subseq_of_tendsto_atTop ht₁
  obtain ⟨v,hv',hg'⟩ := strictMono_subseq_of_tendsto_atTop (ht₂.comp hu'.tendsto_atTop)
  refine ⟨ξ,lt_min hε (_root_.half_pos hη),_,_,hf'.comp hv',hg',fun n => ?_⟩
  have he : ξ < η := (min_le_right ..).trans_lt (half_lt_self hη)
  refine he.trans_le ((hu (u (v n))).trans (measureReal_mono ?_))
  intro w hw
  exact (min_le_left ..).trans_lt (show ε < |Area.cutoff a μ (D₀ (f (u (v n)))) w -
    Area.cutoff a μ (D₀ (g (u (v n)))) w| from hw)

theorem gap_with_rows (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, ∃ B > 1, ∃ K > 0, ∃ C > 0, ∃ H G, ∃ d : ℕ → ℝ,
      StrictAnti d ∧ (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ j, 2 ≤ j → fineRow a μ B K C H G j (d j)) ∧
      ∃ ψ φ : ℕ → ℕ, StrictMono ψ ∧ StrictMono φ ∧
        ∀ n, ξ < (base a).real (Area.apart a μ (d (ψ n)) (d (φ n)) ξ) := by
  obtain ⟨B,hB,K,hK,C,hC,H,G,hs⟩ := ranked_trials ha hl hμ
  obtain ⟨d,hm,hd,ht,hrow⟩ := prescribed_cutoffs hs
  obtain ⟨ξ,hξ,hg⟩ := separated_subsequences ha hl hμ hd ht
  exact ⟨ξ,hξ,B,hB,K,hK,C,hC,H,G,d,hm,hd,ht,hrow,hg⟩

/-- One choice of parameters and cutoffs works simultaneously in all
conditional and counting estimates and in the final extraction. -/
theorem gap_with_estimates (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, ∃ B > 1, ∃ K > 0, ∃ C > 0, ∃ H G, ∃ d : ℕ → ℝ,
      StrictAnti d ∧ (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ j, 2 ≤ j → d j ∈ Ioc (0:ℝ) ((grid j)^(StableHeat.p a)/(j:ℝ)) ∧
        ∃ U : Rule, U.j = j ∧ U.H = G ∧ RowEstimates a (d j) μ B K C H U) ∧
      ∃ ψ φ : ℕ → ℕ, StrictMono ψ ∧ StrictMono φ ∧
        ∀ n, ξ < (base a).real (Area.apart a μ (d (ψ n)) (d (φ n)) ξ) := by
  obtain ⟨ξ,hξ,B,hB,K,hK,C,hC,H,G,d,hm,hd,ht,hrow,hg⟩ := gap_with_rows ha hl hμ
  exact ⟨ξ,hξ,B,hB,K,hK,C,hC,H,G,d,hm,hd,ht,
    fun j hj => estimates_at_scale (hrow j hj) hj,hg⟩

theorem gap_from_cauchy (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, Area.Gap a μ ξ := by
  obtain ⟨ξ,hξ,_,_,_,_,_,_,_,_,d,_,hd,ht,_,ψ,φ,hψ,hφ,hs⟩ := gap_with_estimates ha hl hμ
  exact ⟨ξ,hξ,d ∘ ψ,d ∘ φ,fun _ => hd _,fun _ => hd _,
    ht.comp hψ.tendsto_atTop,ht.comp hφ.tendsto_atTop,hs⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.no_cauchy_sequence
#print axioms StableHeat.Cut.Ranked.separated_subsequences
#print axioms StableHeat.Cut.Ranked.gap_with_rows
#print axioms StableHeat.Cut.Ranked.gap_with_estimates
#print axioms StableHeat.Cut.Ranked.gap_from_cauchy

