import checks.LivePairEstimate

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
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

variable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0)
include ha hd hu hv hf hg h

lemma live_comparison (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A) (hB : A ⊆ running (pairExit a d u v f g) s) :
    (∫ w in A, pairProduct a d u v f g L t w ∂base a) ≤
      ∫ w in A, pairProduct a d u v f g L s w ∂base a := by
  let E := fun n : ℕ => running (pairLimitTime a d u v f g n) s
  let F := fun n : ℕ => (E n).indicator (localProduct a d u v f g L n t)
  have hm (n) : MeasurableSet (E n) := running_meas (limited_stops a d u v hf hg _) s
  have hi (n) : Integrable (F n) (base a) :=
    (local_int a d u v hf hg (Nat.cast_nonneg n) (hs.trans ht)).indicator (hm n)
  refine (fatou_bound (Y := F) (P := (base a).restrict A)
    (X := pairProduct a d u v f g L t) (fun n => (hi n).integrableOn)
    (fun n => ae_of_all _ fun w => indicator_nonneg (fun w _ =>
      local_nn a d u v f g L (Nat.cast_nonneg n) t w) w) ?_
    (fun n => truncated_live_le ha hd hu hv hf hg h (Nat.cast_nonneg n) hs ht hA hB)).2
  filter_upwards [ae_restrict_mem ((flow a).le _ _ hA),ae_restrict_of_ae (cap_late ha hd u v s),
    ae_restrict_of_ae (local_eventual ha hd hu hv hf hg t)] with w hw hc he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc,he] with n hn en
  have hh : w ∈ E n := lt_min (hB hw) hn
  exact en.symm.trans (indicator_of_mem hh _).symm

lemma pair_comparison (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, pairProduct a d u v f g L t w ∂base a) ≤
      ∫ w in A, pairProduct a d u v f g L s w ∂base a := by
  have hτ := pair_stops a d u v hf hg
  refine after_halt (D := fullValue a d u v f g L) hτ ht hA
    (pair_budget ha hd hu hv hf hg h hs).int (pair_budget ha hd hu hv hf hg h (hs.trans ht)).int ?_
  have hm := hA.inter (running_read hτ s)
  refine (live_comparison ha hd hu hv hf hg h hs ht hm inter_subset_right).trans_eq ?_
  apply setIntegral_congr_fun ((flow a).le _ _ hm)
  intro w hw
  rw [pairProduct,held,halt_of_le (le_of_lt (show ↑s < pairExit a d u v f g w from hw.2))]

/-- Nonnegative supermartingale stopped at the first strict loss of
either half-mass condition. The reading at exit itself is retained. -/
theorem pair_supermartingale :
    Supermartingale (fun r : ℝ≥0 => pairProduct a d u v f g L r)
      (HalfLine.shorten (flow a)) (base a) ∧
    ∀ t, 0 ≤ t → 0 ≤ᵐ[base a] pairProduct a d u v f g L t :=
  ⟨super_of_tests (product_read a d u v hf hg)
    (fun _ ht => (pair_budget ha hd hu hv hf hg h ht).int)
    (fun hs ht _ hA => pair_comparison ha hd hu hv hf hg h hs ht hA),
   fun _ ht => (pair_budget ha hd hu hv hf hg h ht).nn⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.live_comparison
#print axioms StableHeat.Cut.Concentration.pair_comparison
#print axioms StableHeat.Cut.Concentration.pair_supermartingale

