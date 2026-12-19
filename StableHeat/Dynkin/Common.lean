import StableHeat.Dynkin.Clip
import StableHeat.Poisson.Add

/-! The common-noise action. Its integrand contains the power of the sum
of the two amplitudes at the same location. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ I : Ω → ℝ}

def frozen (u : Density Ω) (σ : Ω → ℝ) (ω : Ω) (r : ℝ) :=
  clip (σ ω) (sectionAt u ω) r

def common (a : ℝ) (u v : Density Ω) (φ ψ : ℝ → ℝ) (σ τ : Ω → ℝ)
    (s t : ℝ) (ω : Ω) (p : Mark) :=
  integrand a u φ σ s t ω p + integrand a v ψ τ s t ω p

omit m in
lemma mark_value (ha : 0 < a) (u : Density Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ) (s t ω p) :
    integrand a u φ σ s t ω p =
      if p.1 ∈ Ioc s t then φ p.2.1 * root a (frozen u σ ω p.1 p.2.1) * p.2.2 else 0 := by
  unfold integrand
  simp only [← clipped_interval,mem_inter_iff,mem_Iic]
  by_cases h : p.1 ∈ Ioc s t
  · by_cases hp : p.1 ≤ σ ω
    · simp [h,hp,root,frozen,clip,sectionAt]
    · simp [h,hp,root,frozen,clip,zero_rpow (inv_pos.mpr ha).ne']
  · simp [h]

omit m in
lemma common_value (ha : 0 < a) (u v : Density Ω) (φ ψ : ℝ → ℝ) (σ τ : Ω → ℝ)
    (s t ω p) :
    common a u v φ ψ σ τ s t ω p =
      if p.1 ∈ Ioc s t then
        amp a φ ψ (frozen u σ ω p.1) (frozen v τ ω p.1) p.2.1 * p.2.2 else 0 := by
  simp only [common,mark_value ha,amp,add_mul]
  split <;> simp

theorem common_action (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hφ : Plus B φ) (hψ : Plus B ψ)
    (hu : ∀ r ω y, 0 ≤ u r ω y) (hv : ∀ r ω y, 0 ≤ v r ω y)
    (hi : IsIntegral N True s t (common a u v φ ψ σ τ s t) I) :
    (fun ω => action (intensity a) (common a u v φ ψ σ τ s t ω)) =ᵐ[P]
      fun ω => ∫ r in Ioc s t, energy a φ ψ (frozen u σ ω r) (frozen v τ ω r) := by
  filter_upwards [hi.cost] with ω hw
  let f := fun p => κ |common a u v φ ψ σ τ s t ω p|
  let g := fun r => energy a φ ψ (frozen u σ ω r) (frozen v τ ω r)
  have hl : Ioc s t ⊆ Ioi 0 := fun _ hr => hs.trans_lt hr.1
  change (∫ p, f p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) = ∫ r in Ioc s t, g r
  change Integrable f ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) at hw
  rw [integral_prod _ hw,← Measure.restrict_restrict_of_subset hl,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hw.prod_right_ae] with r hr
  rw [integral_prod _ hr]
  by_cases ht : r ∈ Ioc s t
  · rw [indicator_of_mem ht]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hp := amp_nn a hφ hψ (clip_nn (f := sectionAt u ω) (fun r => hu r ω) (σ ω) r)
      (clip_nn (f := sectionAt v ω) (fun r => hv r ω) (τ ω) r) y
    change 0 ≤ amp a φ ψ (frozen u σ ω r) (frozen v τ ω r) y at hp
    dsimp only
    rw [← Levy.laplace ha hp]
    apply integral_congr_ae
    filter_upwards [Levy.ae_pos a] with z hz
    simp only [f,common_value (zero_lt_one.trans ha.1),ite_eq_left ht,
      abs_of_nonneg (mul_nonneg hp hz.le),κ]
  · rw [indicator_of_notMem ht]
    simp only [f,common_value (zero_lt_one.trans ha.1),ite_eq_right ht,abs_zero,κ_zero,integral_zero]

def bothI (X Y : Path Ω) (φ ψ : ℝ → ℝ) (σ τ : Ω → ℝ) (s t : ℝ) (ω : Ω) :=
  innovation X φ σ s t ω + innovation Y ψ τ s t ω

omit [IsProbabilityMeasure P] in
lemma common_integral {σ τ : ℕ → Ω → ℝ} (hx : TestedUntil N X u σ t) (hy : TestedUntil N Y v τ t)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ)
    (hs : 0 ≤ s) (hst : s ≤ t) (n) :
    IsIntegral N True s t (common a u v φ ψ (σ n) (τ n) s t)
      (bothI X Y φ ψ (σ n) (τ n) s t) :=
  ((hx n _ hφ _ hs _ hst le_rfl).weaken fun _ => hp.nn).add
    ((hy n _ hψ _ hs _ hst le_rfl).weaken fun _ => hq.nn)

end StableHeat.SPDE.Dynkin
