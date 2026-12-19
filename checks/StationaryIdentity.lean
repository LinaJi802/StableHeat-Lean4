import checks.StationaryTerms

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

/-- Keep the three integrals separately before Fubini in physical time. -/
lemma stationary_law (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    let D₀ := fun w : Ω × ℝ => deriv (fun r => offset q ε X Y w.2 r x w.1) h
    let J₀ := feeAt q ε a h x u v
    Integrable D₀ (clock P s t) ∧ Integrable J₀ (Ito.marks P a s t) ∧
    pay q ε P X Y t h x - pay q ε P X Y s h x =
      (∫ w, D₀ w ∂clock P s t) + ∫ p, J₀ p ∂Ito.marks P a s t := by
  have hi := fixed_drift_law q hx hy ha hs ht hh x he
  have hd := fixed_dir_ae q hx hy hs hh t x he
  have hj := hi.jumps
  have hu := hi.identity
  erw [integral_congr_ae hd] at hu
  simp only [still,Ito.sample,fixed_charge_eq,fixed_ends] at hu hj
  exact ⟨hi.drift.congr hd,hj,hu⟩

theorem stationary_identity (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    let D₀ := fun z => deriv (fun r => pay q ε P X Y z r x) h
    let J₀ := fun z => income q ε P a u v z h x
    IntegrableOn D₀ (Ioc s t) ∧ IntegrableOn J₀ (Ioc s t) ∧
    pay q ε P X Y t h x - pay q ε P X Y s h x =
      (∫ z in Ioc s t, D₀ z) + ∫ z in Ioc s t, J₀ z := by
  obtain ⟨hi,hj,hk⟩ := stationary_law q hx hy ha hs ht hh x he
  have hd : (fun z => ∫ w, deriv (fun r => offset q ε X Y z r x w) h ∂P) =ᵐ[volume.restrict (Ioc s t)]
      fun z => deriv (fun r => pay q ε P X Y z r x) h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact (pay_diff q hx hy (hs.trans hz.1.le) (half_pos hh) (half_lt_self hh) he x).2.1.deriv.symm
  rw [Ito.marks] at hj hk
  have hu := hj.integral_prod_left
  rw [clock] at hi hu
  rw [integral_prod _ hj,clock,integral_prod_symm _ hi,integral_congr_ae hd,
    integral_prod_symm _ hu] at hk
  exact ⟨hi.integral_prod_right.congr hd, hu.integral_prod_right,hk⟩

end StableHeat.Physical

#print axioms StableHeat.Physical.stationary_law
#print axioms StableHeat.Physical.stationary_identity

