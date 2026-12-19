import checks.DominatedMarks

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

theorem Tested.stopped (h : Tested N X f F) (hc : Controlled a u f F) (hk : Known ℱ F)
    (H : Paper.Process P ℱ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Test f) (hl : Localization P ℱ X τ) (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) :
    IsIntegral N False s t (held F (τ n) s t) (innovation X f (τ n) s t) := by
  have hm := held_known (s := s) (t := t) hk (hl.stopping n)
  have hi := hc.integrable hk H ha hf hl n hs t
  suffices hh : LocalIntegral N s t (held F (τ n) s t)
      (innovation X f (τ n) s t) by
    refine hh.signed hs ht hm hi ?_ (fun e => e.elim)
    intro w p hp
    simp [held,segmentField,hp]
  refine LocalIntegral.dominated ht (fun j => h.grid hf H.cadlag (hl.stopping n) j hs ht)
    ⟨hm.meas,hi.prod_right_ae⟩ ?_
    (ae_of_all _ fun w => ae_of_all _ fun p => rounded_limit _ ht _ _ _) ?_
  · filter_upwards [(H.finite ha hs t hf).finite] with w hw
    exact ⟨_,hw,fun j => ae_of_all _ fun p =>
      (rounded_le F (τ n) j ht w p).trans (hc.segment w p)⟩
  · filter_upwards [H.cadlag] with w hw
    have hw' : ∀ w' : Ω, IsCadlag (fun r => (fun r (_ : Ω) => X r w) (max r 0) w') := fun _ => hw
    exact upper_output_limit (X := fun r (_ : Ω) => X r w) hw' hf hs ht (τ n) w

def Weak (N : Noise a P ℱ) (d : ℝ) (X : Path Ω) (u : Density Ω) :=
  ∀ f, Test f → Tested N X f (Manuscript.Mesh.cutoff a d f u)

theorem Weak.stopped (h : Weak N d X u) (H : Paper.Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hl : Localization P ℱ X τ) (n : ℕ)
    (hf : Test f) (ht : 0 ≤ t) :
    IsIntegral N False 0 t (held (Manuscript.Mesh.cutoff a d f u) (τ n) 0 t)
      (innovation X f (τ n) 0 t) :=
  (h f hf).stopped (controlled hd) (Manuscript.Mesh.cutoff_known _ _ hf.meas H.predictable)
    H ha hf hl n le_rfl ht

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Tested.stopped
#print axioms StableHeat.Truncated.Weak.stopped

