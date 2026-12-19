import checks.BandTilt
import checks.DensityInterface

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def dampedCost (P : Measure Ω) (b : ℝ) (R : Ω → ℝ) :=
  2*exp 1/b * ∫ w, damped b R w ∂P

theorem three_windows (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
    ∀ R ∈ ({Bands.heat X s h x, Bands.heat Y s h x, amount X Y s h x} : Set (Ω → ℝ)),
    Integrable (damped b R) P ∧
    P.real (band R b) ≤ dampedCost P b R ∧
    dampedCost P b R ≤ 2*exp 1/b *
      ((∫ w, damped b (Bands.heat X s h x) w ∂P) + ∫ w, damped b (Bands.heat Y s h x) w ∂P) ∧
    2*exp 1/b * ((∫ w, damped b (Bands.heat X s h x) w ∂P) +
      ∫ w, damped b (Bands.heat Y s h x) w ∂P) ≤ C*b^(Qr a) := by
  obtain ⟨K,hK,hk⟩ := hx.joint_direct ha zero_lt_one 0 hτ
  obtain ⟨L,hL,hl⟩ := hy.joint_direct ha zero_lt_one 0 hτ
  refine ⟨2*exp 1*(K+L),by positivity,fun s hs h hh b hb x R hR => ?_⟩
  have hp := (rpow_pos_of_pos hh _).trans_le hb
  have hk' := (hk s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩
  have hl' := (hl s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩
  rw [JointBound,one_mul] at hk' hl'
  have hX := heat_meas hx (hτ.le.trans hs) hh x
  have hY := heat_meas hy (hτ.le.trans hs) hh x
  have hr : Measurable R ∧ ∀ w, 0 ≤ R w := by
    simp only [mem_insert_iff,mem_singleton_iff] at hR
    rcases hR with rfl|rfl|rfl
    · exact ⟨hX,heat_nn _ _ hh _⟩
    · exact ⟨hY,heat_nn _ _ hh _⟩
    · exact ⟨hX.add hY,amount_nn _ _ _ hh _⟩
  obtain ⟨hi,hi'⟩ := damped_sum hp hr.1 (heat_nn X s hh x) (heat_nn Y s hh x)
    hR hk'.1 hl'.1
  refine ⟨hi,damped_window hp hr.1 hr.2 hi,mul_le_mul_of_nonneg_left hi' (by positivity),
    (mul_le_mul_of_nonneg_left (add_le_add hk'.2 hl'.2) (by positivity)).trans_eq ?_⟩
  rw [rpow_add hp,rpow_one]
  unfold Qr
  field_simp

end Details

end Manuscript

#print axioms Manuscript.Details.three_windows

