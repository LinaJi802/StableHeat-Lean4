import checks.PairExitExact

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

def haltTime (τ : World → WithTop ℝ) (t : ℝ) (w : World) : ℝ :=
  (min (τ w) (↑t)).untopA

lemma halt_coe (τ : World → WithTop ℝ) (t : ℝ) (w : World) : ↑(haltTime τ t w) = min (τ w) (↑t : WithTop ℝ) := by
  have hn : min (τ w) ↑t ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..)
  unfold haltTime
  generalize min (τ w) ↑t = q at *
  lift q to ℝ using hn
  rfl

lemma halt_le (τ t w) : haltTime τ t w ≤ t := by
  rw [← WithTop.coe_le_coe,halt_coe]
  exact min_le_right ..

lemma halt_mem (hτ : ↑(0:ℝ) ≤ τ w) (ht : 0 ≤ t) : haltTime τ t w ∈ Icc (0:ℝ) t :=
  ⟨by rw [← WithTop.coe_le_coe,halt_coe]; exact le_min hτ (WithTop.coe_le_coe.mpr ht),halt_le ..⟩

lemma halt_of_le (h : ↑t ≤ τ w) : haltTime τ t w = t := by
  rw [← WithTop.coe_eq_coe,halt_coe,min_eq_right h]

lemma halt_of_ge (h : τ w ≤ ↑s) (ht : s ≤ t) : haltTime τ t w = haltTime τ s w := by
  rw [← WithTop.coe_eq_coe,halt_coe,halt_coe,
    min_eq_left (h.trans (WithTop.coe_le_coe.mpr ht)),min_eq_left h]

lemma halt_read (hτ : IsStoppingTime (flow a) τ) (t : ℝ) :
    Measurable[flow a t] (haltTime τ t) := by
  refine measurable_of_Iic fun s => ?_
  rcases le_or_gt t s with h|h
  · have he : haltTime τ t ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun w => (halt_le τ t w).trans h
    rw [he]
    exact MeasurableSet.univ
  have he : haltTime τ t ⁻¹' Iic s = {w | τ w ≤ ↑s} := by
    ext w
    change haltTime τ t w ≤ s ↔ τ w ≤ ↑s
    rw [← WithTop.coe_le_coe,halt_coe,min_le_iff,WithTop.coe_le_coe,or_iff_left (not_le.mpr h)]
  rw [he]
  exact (flow a).mono h.le _ (hτ s)

lemma halt_at_state (hτ : IsStoppingTime (flow a) τ) (d μ t) :
    Measurable[flow a t] (fun w => state a d μ (haltTime τ t w) w) := by
  have hm := halt_read hτ t
  refine past_map (mstate _ _ _ (hm.mono ((flow a).le _) le_rfl) measurable_id') ?_
  intro w p hp
  have he : haltTime τ t (mark a w p) = haltTime τ t w := by
    exact ((hm (measurableSet_singleton (haltTime τ t w))).2 w p hp).mpr (mem_singleton _)
  rw [he,state_before _ _ _ _ _ _ ((halt_le ..).trans_lt hp)]

lemma halt_evolve (hτ : IsStoppingTime (flow a) τ) (d u t) :
    Measurable[flow a t] (fun w => evolve a d u (haltTime τ t w) w) :=
  (halt_at_state hτ d u.1 t).prodMk (halt_at_state hτ d u.2 t)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.halt_mem
#print axioms StableHeat.Cut.Concentration.halt_read
#print axioms StableHeat.Cut.Concentration.halt_evolve

