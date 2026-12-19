import checks.ReadHaltedPair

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

lemma after_halt (hτ : IsStoppingTime (flow a) τ) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A)
    (hi : Integrable (held τ D s) (base a)) (hj : Integrable (held τ D t) (base a))
    (h : (∫ w in A ∩ running τ s, held τ D t w ∂base a) ≤
      ∫ w in A ∩ running τ s, D s w ∂base a) :
    (∫ w in A, held τ D t w ∂base a) ≤ ∫ w in A, held τ D s w ∂base a := by
  have hm := (flow a).le _ _ (hA.inter (running_read hτ s))
  have he : (∫ w in A ∩ running τ s, D s w ∂base a) =
      ∫ w in A ∩ running τ s, held τ D s w ∂base a := by
    apply setIntegral_congr_fun hm
    intro w hw
    rw [held,halt_of_le (le_of_lt (show ↑s < τ w from hw.2))]
  have he' : (∫ w in A \ (A ∩ running τ s), held τ D t w ∂base a) =
      ∫ w in A \ (A ∩ running τ s), held τ D s w ∂base a := by
    apply setIntegral_congr_fun (MeasurableSet.diff ((flow a).le _ _ hA) hm)
    intro w hw
    have hs : τ w ≤ ↑s := le_of_not_gt fun hn => hw.2 ⟨hw.1,hn⟩
    rw [held,held,halt_of_ge hs ht]
  rw [setIntegral_sdiff hm hj.integrableOn inter_subset_left,
    setIntegral_sdiff hm hi.integrableOn inter_subset_left] at he'
  linarith only [h,he,he']

theorem local_comparison (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0)
    (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, localProduct a d u v f g L K t w ∂base a) ≤
    ∫ w in A, localProduct a d u v f g L K s w ∂base a := by
  have hτ := limited_stops a d u v hf hg K
  exact after_halt (D := discounted a d u v f g L K) hτ ht hA
    (local_int a d u v hf hg hk hs) (local_int a d u v hf hg hk (hs.trans ht))
    (running_estimate ha hd hu hv hf hg h hk hs ht
      (hA.inter (running_read hτ _)) inter_subset_right)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.after_halt
#print axioms StableHeat.Cut.Concentration.local_comparison

