import checks.ThinMeasurable

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)

lemma band_budget (hg : GoodAt P X Y u v a C E s y) (hξ : 0 < ξ) :
    Budget P (fun ω => bandInd ξ (w u v s y ω)) (E*ξ^Qr a) := by
  let V := {ω | 0 < w u v s y ω ∧ w u v s y ω ≤ ξ}
  have hm : MeasurableSet V := (measurableSet_lt
    (measurable_const (a := (0:ℝ))) hg.meas).inter (measurableSet_le hg.meas measurable_const)
  have he : (fun ω => bandInd ξ (w u v s y ω)) = V.indicator (fun _ => (1:ℝ)) := by
    ext ω
    simp [bandInd,V,indicator]
  refine ⟨ae_of_all _ (fun _ => band_nonneg _ _),?_,?_⟩
  · rw [he]
    exact (integrable_const _).indicator hm
  rw [he]
  exact (integral_indicator_one hm).trans_le (hg.small _ hξ)

lemma thin_at (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hE : 0 < E)
    (hξ : 0 < ξ) (hh : 0 < h) (x B)
    (hg : ∀ᵐ y, GoodAt P X Y u v a C E s y) :
    Budget P (fun ω => thin u v h ξ B (x,s,ω)) (E*ξ^Qr a) := by
  let F : ℝ × Ω → ℝ := fun z => thinKernel u v h ξ B (x,s,z.2) z.1
  have hm : Measurable F := thin_meas hx.predictable hy.predictable h B
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd)) measurable_const measurable_fst
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).prod P] F :=
    ae_of_all _ fun _ => (thin_bounds _ _ hh _ _ _ _).1
  have hk := (kernel_budget hh x).scale (show 0 ≤ E*ξ^Qr a by positivity)
  rw [mul_one] at hk
  apply Budget.integrate (f := F)
  refine Budget.prod hm hn hk ?_
  filter_upwards [hg] with y hy'
  rw [mul_comm (E*ξ^Qr a)]
  refine ((band_budget hy' hξ).scale (heat_pos hh x y).le).mono
    (hm.comp (measurable_const.prodMk measurable_id')) ?_ ?_
  · exact ae_of_all _ fun _ => (thin_bounds _ _ hh _ _ _ _).1
  exact ae_of_all _ fun _ => (thin_bounds _ _ hh _ _ _ _).2

end Details

end Manuscript

#print axioms Manuscript.Details.band_budget
#print axioms Manuscript.Details.thin_at

