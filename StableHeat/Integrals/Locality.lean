import StableHeat.Integrals.Event
import StableHeat.Paper.Algebra

/-! Continuity and equality on an event for integrals defined by convergence in probability. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {F : Field Ω} {N : Noise a P ℱ} {Z U : ℕ → Ω → ℝ} {D : ℕ → Field Ω}

variable [IsProbabilityMeasure P] {A : Set Ω} {X Y : Ω → ℝ} {G : Field Ω}

theorem LocalIntegral.vanish_on {T : ℕ → ℝ}
    (hh : ∀ n, LocalIntegral N s (T n) (D n) (Z n)) (ht : ∀ n, s ≤ T n)
    (hA : MeasurableSet A) (hc : ∀ᵐ w ∂P, w ∈ A →
      Tendsto (fun n => charge a (D n) (fun _ _ => 0) w) atTop (𝓝 0)) :
    ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      ∀ᵐ w ∂P, w ∈ A → Tendsto (fun n => Z (l n) w) atTop (𝓝 0) := by
  choose G Y V hy hg he using fun n => (hh n).approx
  let R n j := charge a (G n j) (D n)
  let S n j w := Y n j w - Z n w
  have hr (n j) : Measurable (R n j) :=
    charge_meas _ (hy n j).plan.measurable (hh n).field.meas
  have hs (n j) : Measurable (S n j) :=
    (((hy n j).adapted (ht n)).1.sub ((hh n).adapted (ht n))).mono (ℱ.le _) le_rfl
  have hb n := clip_bound (hr n) (clip_expectation (hr n) (hg n)) n
  have hs' n : ∀ᵐ w ∂P, Tendsto (fun j => S n j w) atTop (𝓝 0) := by
    filter_upwards [he n] with w hw
    simpa only [S,sub_self] using hw.sub_const (Z n w)
  have ha n := clip_bound (hs n) (clip_expectation (hs n) (hs' n)) n
  choose k hk hl using fun n => ((hb n).and (ha n)).exists
  have hu := clip_ae (Z := fun n => R n (k n)) (fun _ => hr _ _) hk
  have hv := clip_ae (Z := fun n => S n (k n)) (fun _ => hs _ _) hl
  have hz := (LocalIntegral.zero N s s).field
  have h₀ : ∀ᵐ w ∂P, Tendsto (fun n => A.indicator (V n (k n)) w) atTop (𝓝 0) := by
    filter_upwards [hu,hc,ae_all_iff.mpr fun n => charge_tri (hy n (k n)).finiteAction
      (hh n).field hz] with w h₁ h₂ hw
    by_cases ha : w ∈ A
    swap
    · simp only [indicator_of_notMem ha]
      exact tendsto_const_nhds
    have hi := (h₁.add (h₂ ha)).const_mul 4
    rw [add_zero,mul_zero] at hi
    simp only [indicator_of_mem ha]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun n => (hy n (k n)).nn w)
    intro n
    dsimp only
    rw [← ((hy n (k n)).properties w).2.2.2]
    have h' := hw n
    simpa only [charge,sub_zero,toll,action,R] using h'
  obtain ⟨l,hl,hv'⟩ := Elementary.vanish_on (T := T) (D := fun n => G n (k n))
    (Z := fun n => Y n (k n)) (U := fun n => V n (k n)) hA (fun n => hy n (k n)) ht h₀
  refine ⟨l,hl,?_⟩
  filter_upwards [hv',hv] with w hx hw ha
  simp only [indicator_of_mem ha] at hx
  simpa only [S,comp_apply,sub_sub_cancel,sub_zero] using hx.sub (hw.comp hl)

theorem LocalIntegral.on_event (h : LocalIntegral N s t F X) (g : LocalIntegral N s t G Y)
    (ht : s ≤ t) (hA : MeasurableSet A) (he : ∀ w ∈ A, F w = G w) :
    ∀ᵐ w ∂P, w ∈ A → X w = Y w := by
  obtain ⟨l,_,hl⟩ := LocalIntegral.vanish_on (T := fun _ => t)
    (fun _ => h.add g.neg) (fun _ => ht) hA (by
      refine ae_of_all _ fun w hw => ?_
      simp only [charge,he w hw,add_neg_cancel,sub_zero,toll,abs_zero,κ_zero,integral_zero]
      exact tendsto_const_nhds)
  filter_upwards [hl] with w hw ha
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hw ha))

end StableHeat.Poisson
