import checks.ThinMoment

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

omit [IsProbabilityMeasure P] in
lemma slice_mixed (hg : GoodAt P X Y u v a C E s y) (hh : 0 < h) (ht : h^γ a ≤ ξ)
    (hu : ∀ᵐ ω ∂P, Represents (X s ω) (u s ω))
    (hv : ∀ᵐ ω ∂P, Represents (Y s ω) (v s ω)) :
    Budget P (fun ω => bandInd ξ (w u v s y ω) * Aₛ u v (3*h) (y,s,ω)) (C*ξ^(1+Qr a)) := by
  let G := fun ω => bandInd ξ (w u v s y ω) * amount X Y s (3*h) y ω
  have hm : Measurable G := (band_meas measurable_const hg.meas).mul (hg.hm h hh)
  have hn := amount_nn X Y s (show 0 < 3*h by positivity) y
  have hi : Budget P G (C*ξ^(1+Qr a)) := by
    refine (hg.joint h hh ξ ht).mono hm
      (ae_of_all _ (fun ω => mul_nonneg (band_nonneg _ _) (hn ω))) ?_
    refine ae_of_all _ (fun ω => ?_)
    change bandInd ξ (w u v s y ω)*amount X Y s (3*h) y ω ≤
      below ξ (w u v s y ω) (amount X Y s (3*h) y ω)
    unfold bandInd below
    by_cases hz : w u v s y ω ≤ ξ
    · rw [ite_eq_left hz]
      split
      · simp
      simpa only [zero_mul] using hn ω
    simp [hz]
  apply hi.transfer
  filter_upwards [hu,hv] with ω hw hw'
  rw [A_eval hw hw']

theorem thick_at (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hC : 0 < C) (hh : 0 < h) (ht : h^γ a ≤ ξ) (x)
    (hg : ∀ᵐ y, GoodAt P X Y u v a C E s y)
    (hu : ∀ᵐ ω ∂P, Represents (X s ω) (u s ω))
    (hv : ∀ᵐ ω ∂P, Represents (Y s ω) (v s ω)) :
    Budget P (fun ω => thick u v h ξ (x,s,ω)) (C*ξ^(1+Qr a)) ∧
      ∀ᵐ ω ∂P, Integrable (thickKernel u v h ξ (x,s,ω)) := by
  let F : ℝ × Ω → ℝ := fun z => thickKernel u v h ξ (x,s,z.2) z.1
  have hm : Measurable F := thick_meas hx.predictable hy.predictable h
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd)) measurable_const measurable_fst
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).prod P] F :=
    ae_of_all _ fun _ => thick_nn hx hy hh _ _ _
  have hp := (rpow_pos_of_pos hh _).trans_le ht
  have hh' : 0 < 2*h := by positivity
  have hk := (kernel_budget hh' x).scale (show 0 ≤ C*ξ^(1+Qr a) by positivity)
  rw [mul_one] at hk
  have hF : Budget ((volume : Measure ℝ).prod P) F (C*ξ^(1+Qr a)) := by
    refine Budget.prod hm hn hk ?_
    filter_upwards [hg] with y hy'
    rw [mul_comm (C*ξ^(1+Qr a))]
    exact (slice_mixed hy' hh ht hu hv).scale (heat_pos hh' x y).le
  exact ⟨hF.integrate,hF.int.prod_left_ae⟩

end Details

end Manuscript

#print axioms Manuscript.Details.slice_mixed
#print axioms Manuscript.Details.thick_at

