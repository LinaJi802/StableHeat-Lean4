import checks.VariationAfterRestart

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

theorem shifted_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0)
    (hs : 0 ≤ s) (ht : s ≤ t) (hK : 0 ≤ K) :
    Tendsto (fun n => ∫ w, shiftedBracket a d u v f g s t K n w ∂base a) atTop (𝓝 0) := by
  have hh := paired_pace ha hd u v hf hg h (hs.trans ht)
  rw [← integral_zero (μ := base a) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (shift_meas _ _ _ _ hf hg _ _ _ _).aestronglyMeasurable)
    ((buffer_int ha hd u (hs.trans ht) L).mul_const K) ?_ ?_
  · intro n
    filter_upwards [hh] with w hw
    obtain ⟨_,_,hy,_⟩ := hw
    rw [Real.norm_eq_abs,shift_eq,abs_of_nonneg (cross_nn ..)]
    exact (shift_paced hs ht hy).bound (sub_nonneg.mpr ht) hK _ _
  filter_upwards [shifted_components ha hd u v hf hg h hs ht] with w he
  exact he.2 K

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.shifted_limit

