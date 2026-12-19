import checks.SurvivalTransfer

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)
open WindowLimit (limitChance open_lower limit_windows cutChance_mem)
variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

lemma countable_safe (hT : 0 ≤ T) (hm : MonotoneOn f (Icc 0 T))
    (hg : IsRightContinuous (fun t => g (max t 0))) :
    (∀ s ∈ Icc 0 T, f s ≤ g s) ↔ ∀ s ∈ Poisson.clockGrid T, f s ≤ g s := by
  refine ⟨fun h s hs => h s (Poisson.grid_times hT hs),fun h t ht => ?_⟩
  by_contra! h'
  have he : entry T f g = T := by
    refine le_antisymm (entry_mem hT f g).2 (le_csInf (insert_nonempty ..) ?_)
    rintro u (rfl|hu)
    · exact le_rfl
    exact False.elim (hu.2.not_ge (h u hu.1))
  have hh := entry_le hg hm ht h'
  rw [he] at hh
  have hEq := ht.2.antisymm hh
  exact h'.not_ge (h _ (Or.inl hEq))

theorem safe_likely (W : Couple a d μ ν m) (hT : 0 ≤ T)
    (hm : MonotoneOn f (Icc 0 T)) :
    Likely (biased a d μ ν m) x (above (excess a d μ ν) T f) ↔
      1-x ≤ survive a d μ ν m T f := by
  let _ := W.prob
  let E := ⋂ s ∈ Poisson.clockGrid T, {w | f s ≤ excess a d μ ν s w}
  have hE : MeasurableSet E :=
    MeasurableSet.biInter (Poisson.grid_count T) fun _ _ =>
      measurableSet_le measurable_const (mexcess ..)
  have he : {w | above (excess a d μ ν) T f w} =ᵐ[biased a d μ ν m] E := by
    filter_upwards [W.backed.right] with w hw
    simp only [above,E,mem_ofPred_eq,mem_iInter]
    exact countable_safe hT hm hw
  have h' : {w | ¬ above (excess a d μ ν) T f w} =ᵐ[biased a d μ ν m] Eᶜ :=
    he.mono fun _ h => h.not
  rw [Likely,survive,measureReal_congr he,measureReal_congr h',probReal_compl_eq_one_sub hE]
  constructor <;> intro h <;> linarith

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.countable_safe
#print axioms StableHeat.Cut.ShortDip.safe_likely

