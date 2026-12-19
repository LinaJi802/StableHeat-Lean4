import checks.DampingMass
import StableHeat.End.Vanishing
import checks.LogMomentChain

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
open Bands

lemma psi_norm : (∫ x, SPDE.ψ x) = ∫ x, ‖SPDE.ψ x‖ := by
  simp only [Real.norm_of_nonneg (ψ_pos _).le]

lemma omega_norm (hr : r ≤ T+1) :
    (∫ x, omega T r x) = ∫ x, ‖SPDE.ψ x‖ := by
  rw [← psi_norm]
  rcases hr.eq_or_lt with hz|hp
  · simp [omega,hz]
  have hh := sub_pos.mpr hp
  have hf : Slice SPDE.ψ := ⟨ψ_meas,fun x => (ψ_pos x).le,ψ_int⟩
  simpa only [av_eq ψ_meas hh,omega] using av_int hf hh

lemma ratio_norm (hr : r ≤ T+1) :
    (∫ x, ratio T r x ∂spatialWeight) = ∫ x, ‖SPDE.ψ x‖ := by
  have he := weighted T r (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans (omega_norm hr)

omit m in
theorem norm_compare_exact (X Y : SPDE.Path Ω) (hs : 0 ≤ s) (hh : 0 < h)
    (ht : s+h ≤ T+1) (w) :
    normAt T X Y s h w ≤ profile q T X Y s h w + q.δ * ∫ x, ‖SPDE.ψ x‖ := by
  have hn := (norm_budget T X Y s hh w).int
  have hi := (local_budget q T X Y s hh w).int
  have hc := (ratio_budget (show s+h ∈ Icc 0 (T+1) from ⟨add_nonneg hs hh.le,ht⟩)).int.mul_const q.δ
  refine (integral_mono hn (hi.add hc) ?_).trans_eq ?_
  · intro x
    have hp := mul_le_mul_of_nonneg_left
      (q.abs_le_φ (Bands.heat X s h x w-Bands.heat Y s h x w) (amount_nn X Y s hh x w)) (ratio_pos T (s+h) x).le
    rw [mul_add] at hp
    exact hp
  · rw [integral_add' hi hc,integral_mul_const,ratio_norm ht,mul_comm _ q.δ]
    rfl

end Details

end Manuscript

#print axioms Manuscript.Details.psi_norm
#print axioms Manuscript.Details.omega_norm
#print axioms Manuscript.Details.ratio_norm
#print axioms Manuscript.Details.norm_compare_exact

