import checks.RankedTrials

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


variable {D₀ : ℕ → ℝ} {G₀ : Mix.Bounds}

/-- The scales, the selection rules and the cutoffs are chosen before
the limiting random variable or its coarse conditional expectations. -/
def fineRow (a : ℝ) (μ : State) (B K C : ℝ) (H : Target) (G : Mix.Bounds) (j : ℕ) (d : ℝ) :=
  d ∈ Ioc (0:ℝ) ((grid j)^(StableHeat.p a)/(j:ℝ)) ∧
    ∃ U : Rule, U.j = j ∧ U.H = G ∧ Setup a d μ B K H U ∧
      C ≤ ∫ o, value U a d μ B K o ∂sample a

lemma row_eventually (hs : Trials a μ B K C H G₀) (hj : 2 ≤ j) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), fineRow a μ B K C H G₀ j d := by
  obtain ⟨U,hU,hG,hu⟩ := hs j hj
  have hp : (0:ℝ) < (grid j)^(StableHeat.p a)/(j:ℝ) :=
    div_pos (rpow_pos_of_pos (grid_pos _) _) (by exact_mod_cast (show 0 < j by omega))
  filter_upwards [hu,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with d hd hl hh
  exact ⟨⟨hl,le_of_lt hh⟩,U,hU,hG,hd.1,hd.2⟩

theorem ranked_extraction (hs : Trials a μ B K C H G₀)
    (hd : ∀ n, 0 < D₀ n) (ht : Tendsto D₀ atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j, 2 ≤ j → fineRow a μ B K C H G₀ j (D₀ (ψ j)) := by
  have hu : Tendsto D₀ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.mpr ⟨ht,tendsto_principal.mpr (.of_forall hd)⟩
  refine extraction_forall_of_eventually (P := fun j k =>
    2 ≤ j → fineRow a μ B K C H G₀ j (D₀ k)) (fun j => ?_)
  by_cases hj : 2 ≤ j
  · exact (hu.eventually (row_eventually hs hj)).mono fun _ h _ => h
  exact .of_forall fun _ h => (hj h).elim

theorem prescribed_cutoffs (hs : Trials a μ B K C H G₀) :
    ∃ d : ℕ → ℝ, StrictAnti d ∧ (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ j, 2 ≤ j → fineRow a μ B K C H G₀ j (d j) := by
  obtain ⟨ψ,hψ,he⟩ := ranked_extraction hs grid_pos Mix.grid_lim
  have hgrid : StrictAnti grid := strictAnti_nat_of_succ_lt fun i => by
    rw [Mix.grid_succ]
    exact half_lt_self (grid_pos _)
  exact ⟨grid ∘ ψ,fun _ _ h => hgrid (hψ h),fun _ => grid_pos _,
    Mix.grid_lim.comp hψ.tendsto_atTop,he⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.row_eventually
#print axioms StableHeat.Cut.Ranked.ranked_extraction
#print axioms StableHeat.Cut.Ranked.prescribed_cutoffs

