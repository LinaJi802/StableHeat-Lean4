import StableHeat.Dynkin.Fixed

/-! A varying majorant with preserved expectation. This prevents a hidden
uniform boundedness assumption on all values of the random total mass. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {X Y : ℕ → Ω → ℝ} {f g : Ω → ℝ}

lemma lower (hi : ∀ n, Integrable (X n) P) (hn : ∀ n, 0 ≤ᵐ[P] X n)
    (hf : Integrable f P) (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (f ω))) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (∫ ω, f ω ∂P)) ∧ ∀ n, z n ≤ ∫ ω, X n ω ∂P := by
  have hp : 0 ≤ᵐ[P] f := by
    filter_upwards [h,ae_all_iff.mpr hn] with ω hw he
    exact ge_of_tendsto' hw he
  refine ⟨fun n => ∫ ω, min (X n ω) (f ω) ∂P,?_,
    fun n => integral_mono ((hi n).inf hf) (hi n) (fun _ => min_le_left _ _)⟩
  refine tendsto_integral_of_dominated_convergence f (fun n => ((hi n).inf hf).aestronglyMeasurable)
    hf ?_ ?_
  · intro n
    filter_upwards [hp,hn n] with ω hw he
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min he hw)]
    exact min_le_right _ _
  · filter_upwards [h] with ω hw
    simpa using hw.min (tendsto_const_nhds (x := f ω))

theorem moving_limit (hi : ∀ n, Integrable (X n) P) (hj : ∀ n, Integrable (Y n) P)
    (hf : Integrable f P) (hg : Integrable g P)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (f ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (g ω)))
    (hb : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ Y n ω)
    (he : ∀ n, (∫ ω, Y n ω ∂P) = ∫ ω, g ω ∂P) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
  obtain ⟨L,hL,hl⟩ := lower (fun n => (hj n).add (hi n))
    (fun n => (hb n).mono fun ω hw => by
      simp only [Pi.zero_apply,Pi.add_apply]; linarith only [(abs_le.mp hw).1])
    (hg.add hf) (by filter_upwards [hx,hy] with _ h k; exact k.add h)
  obtain ⟨R,hR,hr⟩ := lower (fun n => (hj n).sub (hi n))
    (fun n => (hb n).mono fun ω hw => sub_nonneg.mpr ((le_abs_self _).trans hw))
    (hg.sub hf) (by filter_upwards [hx,hy] with _ h k; exact k.sub h)
  rw [integral_add' hg hf] at hL
  rw [integral_sub' hg hf] at hR
  have l := hL.sub_const (∫ ω, g ω ∂P)
  have r := (tendsto_const_nhds (x := ∫ ω, g ω ∂P)).sub hR
  rw [add_sub_cancel_left] at l
  rw [sub_sub_cancel] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l r
  · intro n
    have hh := hl n
    rw [integral_add' (hj n) (hi n),he] at hh
    linarith
  · intro n
    have hh := hr n
    rw [integral_sub' (hj n) (hi n),he] at hh
    linarith

end StableHeat.SPDE.Dynkin
