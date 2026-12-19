import StableHeat.Paper.Compatibility

/-! A diagonal argument for unbounded predictable integrands and their integrals. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}
variable [IsProbabilityMeasure P]

theorem LocalIntegral.closed (ht : s ≤ t) (hh : ∀ n, LocalIntegral N s t (D n) (Z n))
    (hf : FiniteAction P a F) (hc : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0))
    (hx : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (X w))) :
    LocalIntegral N s t F X := by
  choose G Y V hy hg he using fun n => (hh n).approx
  let R n j := charge a (G n j) (D n)
  let S n j w := Y n j w - Z n w
  have hr (n j) : Measurable (R n j) :=
    charge_meas _ (hy n j).plan.measurable (hh n).field.meas
  have hs (n j) : Measurable (S n j) :=
    (((hy n j).adapted ht).1.sub ((hh n).adapted ht)).mono (ℱ.le _) le_rfl
  have hb n := clip_bound (hr n) (clip_expectation (hr n) (hg n)) n
  have hs' n : ∀ᵐ w ∂P, Tendsto (fun j => S n j w) atTop (𝓝 0) := by
    filter_upwards [he n] with w hw
    simpa only [S,sub_self] using hw.sub_const (Z n w)
  have ha n := clip_bound (hs n) (clip_expectation (hs n) (hs' n)) n
  choose k hk hl using fun n => ((hb n).and (ha n)).exists
  have hu := clip_ae (Z := fun n => R n (k n)) (fun _ => hr _ _) hk
  have hv := clip_ae (Z := fun n => S n (k n)) (fun _ => hs _ _) hl
  refine ⟨hf,fun n => G n (k n),fun n => Y n (k n),fun n => V n (k n),
    fun n => hy _ _,?_,?_⟩
  · filter_upwards [hu,hc,ae_all_iff.mpr fun n =>
      charge_tri (hy n (k n)).finiteAction (hh n).field hf] with w h₁ h₂ hw
    have hi := (h₁.add h₂).const_mul 4
    rw [add_zero,mul_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun _ => charge_nn _ _ _ _) hw
  · filter_upwards [hv,hx] with w h₁ h₂
    simpa only [S,sub_add_cancel,zero_add] using h₁.add h₂

theorem LocalIntegral.dominated (ht : s ≤ t)
    (hh : ∀ n, LocalIntegral N s t (D n) (Z n)) (hf : FiniteAction P a F)
    (hd : ∀ᵐ w ∂P, ∃ B, Integrable B (intensity a) ∧
      ∀ n, ∀ᵐ p ∂intensity a, toll (D n w p) ≤ B p)
    (hl : ∀ᵐ w ∂P, ∀ᵐ p ∂intensity a, Tendsto (fun n => D n w p) atTop (𝓝 (F w p)))
    (hx : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (X w))) :
    LocalIntegral N s t F X := by
  refine LocalIntegral.closed ht hh hf ?_ hx
  filter_upwards [hd,hl,hf.finite] with w h₁ h₂ h₃
  obtain ⟨B,hB,hb⟩ := h₁
  have hu := toll_convergence (u := fun n => D n w) (f := F w)
    (fun n => (hh n).field.at_mark _) hB hb h₂ (hf.at_mark w) h₃
  simpa only [charge,sub_self,toll,abs_zero,κ_zero,integral_zero] using hu

end StableHeat.Poisson

