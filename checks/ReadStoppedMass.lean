import checks.ShiftedStopping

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

lemma state_at (hτ : Bounded (flow a) τ) (d μ) :
    Measurable[hτ.stop.measurableSpace] (fun w => state a d μ (τ w) w) := by
  have hc (t) : Measurable[flow a t] (fun w => state a d μ (min (τ w) t) w) := by
    refine past_map (mstate _ _ _ ((time_meas hτ).min measurable_const) measurable_id') ?_
    intro w p hp
    rw [state_before _ _ _ _ _ _ ((min_le_right _ _).trans_lt hp)]
    rcases lt_or_ge (τ w) p.1 with h|h
    · rw [at_start hτ h]
    · have hv : p.1 ≤ τ (mark a w p) := not_lt.mp (fun he =>
        h.not_gt ((before hτ (le_refl p.1)).mp he))
      rw [min_eq_right (hp.le.trans hv),min_eq_right (hp.le.trans h)]
  intro B hB
  refine ⟨?_,fun t => ?_⟩
  · have he : (fun w => state a d μ (τ w) w) =
        fun w => state a d μ (min (τ w) 1) w := by
      funext w
      rw [min_eq_left (hτ.mem w).2]
    rw [he]
    exact le_iSup (fun i => flow a i) (1:ℝ) _ (hc _ hB)
  apply ((hc t hB).inter (hτ.stop t)).congr
  ext w
  simp only [mem_inter_iff,mem_preimage,Set.mem_ofPred_eq,WithTop.coe_le_coe]
  exact and_congr_left_iff.mpr fun h => by rw [min_eq_left h]

lemma mass_at (hτ : Bounded (flow a) τ) (d μ ν) :
    Measurable[hτ.stop.measurableSpace] (fun w => excess a d μ ν (τ w) w) :=
  (mass_meas.comp (state_at hτ d μ)).sub (mass_meas.comp (state_at hτ d ν))

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.state_at
#print axioms StableHeat.Cut.ShortDip.mass_at

