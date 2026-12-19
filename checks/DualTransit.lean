import checks.AccountedLoss
import checks.RayTrace
import checks.SpectralInterface
import checks.ComparisonLoss

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling

lemma vv_meas (ha : a ∈ Ioo (1:ℝ) 2) (T x : ℝ) :
    Measurable (Function.uncurry (rayV a T x)) :=
  mkernel (spectral_by_energy.1 a ha).smooth.continuous.measurable _ (measurable_const.sub measurable_id')
    measurable_const

lemma ww_meas (E : Geometric.Ground a) (T x : ℝ) :
    Measurable (Function.uncurry (rayW E T x)) :=
  mkernel (G_cont E).measurable _ (measurable_const.sub measurable_id') measurable_const

lemma ray_vary {l : Filter ℝ} {U : ℝ → State}
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hs : s < T)
    (hu : Tendsto U l (𝓝 μ)) (hr : l ≤ 𝓝 s) :
    Tendsto (fun r => transform (rayV a T x r) (U r)) l (𝓝 (transform (rayV a T x s) μ)) ∧
    Tendsto (fun r => transform (rayW E T x r) (U r)) l (𝓝 (transform (rayW E T x s) μ)) := by
  have hp := sub_pos.mpr hs
  have hv : Tendsto (fun r => T-r) l (𝓝 (T-s)) := (tendsto_id.mono_left hr).const_sub T
  obtain ⟨S,_⟩ := (Shooting.canonical a ha).stationary (Shooting.canonical_even ha)
  obtain ⟨R,_⟩ := E.H_stationary (p_bounds ha).1 (p_bounds ha).2
  unfold transform rayV rayW Geometric.kernel Geometric.shape
  simp_rw [F_eq ha,G_eq E,eval_scale]
  exact ⟨((hv.rpow_const (.inl hp.ne')).mul
    (Growth.Laplace.dilation_lim S hu hv hp x)).neg.rexp,
    ((hv.rpow_const (.inl hp.ne')).mul
      ((Growth.Laplace.dilation_lim R hu hv hp x).const_mul _)).neg.rexp⟩

theorem dual_transit (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (ht : t < T) :
    Transit t (rayV a T x) (drift₁ a (rayV a T x)) ∧
    Transit t (rayW E T x) (drift₂ a (rayV a T x) (rayW E T x)) := by
  have hi := inputs_direct ha E (sub_pos.mpr ht) x
  have hv := vv_meas ha T x
  have hw := ww_meas E T x
  constructor
  · refine ⟨hv,?_,⟨_,_,hi.fst,?_⟩,?_⟩
    · exact hv.pow_const a
    · intro s hs
      simp only [drift₁,offset_time,max_eq_left (sub_nonneg.mpr hs.2),
        show t-s+(T-t) = T-s by ring]
      exact ⟨rfl,rfl⟩
    · intro s hs l hl U μ hu
      exact (ray_vary ha E x (hs.2.trans_lt ht) hu (hl.trans nhdsWithin_le_nhds)).1
  · refine ⟨hw,?_,⟨_,_,hi.snd,?_⟩,?_⟩
    · exact (measurable_const.mul (hv.pow_const (a-1))).mul hw
    · intro s hs
      simp only [drift₂,offset_time,max_eq_left (sub_nonneg.mpr hs.2),
        show t-s+(T-t) = T-s by ring]
      exact ⟨rfl,rfl⟩
    · intro s hs l hl U μ hu
      exact (ray_vary ha E x (hs.2.trans_lt ht) hu (hl.trans nhdsWithin_le_nhds)).2

end Details

end Manuscript

#print axioms Manuscript.Details.vv_meas
#print axioms Manuscript.Details.ww_meas
#print axioms Manuscript.Details.ray_vary
#print axioms Manuscript.Details.dual_transit
