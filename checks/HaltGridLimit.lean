import checks.HaltGridIncrement

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

lemma rounded_range (ht : s ≤ t) (hs : ↑s ≤ τ w) (n) :
    s ≤ rounded τ s t n w (n+1) := by
  have hn := (rounded_near ht hs n (n+1)).1
  refine le_trans ?_ hn
  rw [← WithTop.coe_le_coe,halt_coe,knot_last]
  exact le_min hs (WithTop.coe_le_coe.mpr ht)

lemma grid_limit (hs : 0 ≤ s) (ht : s ≤ t) (hτ : IsStoppingTime (flow a) τ)
    (hA : MeasurableSet A) (hB : A ⊆ running τ s)
    (hi : ∀ t, Integrable (D t) (base a))
    (hb : ∀ w t, 0 ≤ t → ‖D t w‖ ≤ K)
    (hr : ∀ᵐ w ∂base a, ∀ r, 0 ≤ r → ContinuousWithinAt (fun q => D q w) (Ici r) r) :
    Tendsto (fun n => ∫ w in A, gridValue D τ s t n (n+1) w ∂base a) atTop
      (𝓝 (∫ w in A, D (haltTime τ t w) w ∂base a)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (grid_int ht hτ hi n (n+1)).integrableOn.aestronglyMeasurable)
    (integrable_const K) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem hA] with w hw
    exact hb _ _ (hs.trans (rounded_range ht (le_of_lt (hB hw)) n))
  filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hr] with w hw h
  have hl : ↑s ≤ τ w := le_of_lt (hB hw)
  have hn : ↑(0:ℝ) ≤ τ w := (WithTop.coe_le_coe.mpr hs).trans hl
  exact (h _ (halt_mem hn (hs.trans ht)).1).tendsto.comp (rounded_tendsto ht hl)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.rounded_range
#print axioms StableHeat.Cut.Concentration.grid_limit

