import checks.ProductDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Loss at a stopping time inside a moving window. The integrability
condition on the product drift is only needed up to the local cutoff. -/
variable {Y L' j H : ℝ → ℝ} {u : ℝ}

structure RelativeBounds (a C b l L T u : ℝ) (j H g : ℝ → ℝ) : Prop where
  costs : IntegrableOn j (Ioc (l/2) T)
  nn : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), 0 ≤ j v
  values : ∀ v ∈ Icc (u-L) (min u T), H v ∈ Icc 0 1
  drift : ∀ᵐ v ∂volume.restrict (Ioc (u-L) (min u T)),
    -(lossRate a C b (u-v))*H v ≤ g v

namespace RelativeBounds
variable (H₀ : RelativeBounds a C b l L T u j H g)
include H₀

lemma stopped_reward (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hu : l/2+L ≤ u) (ht : t ∈ Icc (u-L) (min u T)) :
    reward a C b u (u-L) j H t ∈ Icc 0 1 := by
  have hs : Ioc (u-L) t ⊆ Ioc (l/2) T :=
    Ioc_subset_Ioc (by linarith) (ht.2.trans (min_le_right _ _))
  exact reward_range ha hc hb (H₀.nn.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)))
    (ht.2.trans (min_le_left _ _)) (H₀.values _ ht)

theorem stopped_loss (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hu : l/2+L ≤ u) (ht : t ≤ min u T)
    (hg : IntegrableOn (productDrift a C b u (u-L) j H g) (Ioc (u-L) t)) :
    let M := fluctuation (u-L) t (reward a C b u (u-L) j H)
      (productDrift a C b u (u-L) j H g)
    survival a C b L * H (u-L) + M ≤
      reward a C b u (u-L) j H (max (u-L) t) + loss a C b l L T j u := by
  have hs : Ioc (u-L) t ⊆ Ioc (l/2) T :=
    Ioc_subset_Ioc (by linarith) (ht.trans (min_le_right _ _))
  have h₁ := H₀.nn.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have ht' : Ioc (u-L) t ⊆ Ioc (u-L) (min u T) := Ioc_subset_Ioc_right ht
  have h₂ := H₀.drift.filter_mono (ae_mono (Measure.restrict_mono
    ht' le_rfl))
  have he := loss_local ha hc hb H₀.costs H₀.nn hu (ht.trans (min_le_right _ _)) hg
    (by
      filter_upwards [h₁,h₂,ae_restrict_mem measurableSet_Ioc] with v hv h₃ h₄
      exact product_bound hb ⟨h₄.1,h₄.2.trans (ht.trans (min_le_left _ _))⟩
        (H₀.values _ ⟨h₄.1.le,h₄.2.trans ht⟩) hv h₃)
  dsimp only [fluctuation]
  rw [reward_start]
  linarith only [he]

end RelativeBounds

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.RelativeBounds.stopped_reward
#print axioms StableHeat.Growth.Sampling.RelativeBounds.stopped_loss

