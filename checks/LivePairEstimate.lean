import checks.PairProductFatou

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

lemma truncated_past_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (hk : 0 ≤ K) (hs : 0 ≤ s)
    (hA : MeasurableSet[flow a s] A) (hB : A ⊆ running (pairExit a d u v f g) s) :
    (∫ w in A, discounted a d u v f g L K s w ∂base a) ≤
      ∫ w in A, pairProduct a d u v f g L s w ∂base a := by
  refine integral_mono_ae (discounted_int a d u v hf hg hk s).integrableOn
    (pair_budget ha hd hu hv hf hg h hs).int.integrableOn ?_
  filter_upwards [ae_restrict_mem ((flow a).le _ _ hA),
    ae_restrict_of_ae (hu.evolves ha hd),ae_restrict_of_ae (hv.evolves ha hd)] with w hw h₁ h₂
  have he : ↑s < pairExit a d u v f g w := hB hw
  rw [pairProduct,held,halt_of_le he.le]
  exact discount_le hf hg (h₁ s) (h₂ s) hk

lemma truncated_live_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A) (hB : A ⊆ running (pairExit a d u v f g) s) :
    (∫ w in A, (running (pairLimitTime a d u v f g K) s).indicator
      (localProduct a d u v f g L K t) w ∂base a) ≤
      ∫ w in A, pairProduct a d u v f g L s w ∂base a := by
  have hτ := limited_stops a d u v hf hg K
  rw [setIntegral_indicator (running_meas hτ _)]
  refine (running_estimate ha hd hu hv hf hg h hk hs ht
    (hA.inter (running_read hτ _)) inter_subset_right).trans ?_
  refine le_trans ?_ (truncated_past_le ha hd hu hv hf hg h hk hs hA hB)
  exact setIntegral_mono_set (discounted_int a d u v hf hg hk s).integrableOn
    (ae_of_all _ (discounted_nn _ _ _ _ _ _ _ hk s)) (Eventually.of_forall inter_subset_left)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.truncated_past_le
#print axioms StableHeat.Cut.Concentration.truncated_live_le

