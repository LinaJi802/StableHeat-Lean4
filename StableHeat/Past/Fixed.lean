import StableHeat.Past.Compact

/-! Conditional extension to smooth tests. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ} {A : Set Ω}

variable {p q j k : ℕ → ℝ → ℝ} {d e : ℝ → ℝ}

lemma obs_converges_on {H : ℝ} (A : Set Ω) (hx : Segment N μ X u H) (hy : Segment N η Y v H)
    (hp : Positive B p φ) (hq : Positive B q ψ) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, obs (p n) (q n) (X t ω) (Y t ω) ∂P.restrict A) atTop
      (𝓝 (∫ ω, obs φ ψ (X t ω) (Y t ω) ∂P.restrict A)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (obs_int hx hy ⟨(hp.bound n).bb,hp.nn n⟩
      ⟨(hq.bound n).bb,hq.nn n⟩ ht).integrableOn.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact obs_bound (hp.nn n) (hq.nn n) _ _
  · exact ae_of_all _ fun ω => ((hp.eval (X t ω)).add (hq.eval (Y t ω))).neg.rexp

theorem limit_on (A : Set Ω) (hx : Segment N μ X u t) (hy : Segment N η Y v t) (ha : 0 < a)
    (hp : Positive B p φ) (hq : Positive B q ψ) (hj : Approx B j d) (hk : Approx B k e)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ∀ n, Formula (P.restrict A) X Y u v a s t (p n) (q n) (j n) (k n)) :
    Formula (P.restrict A) X Y u v a s t φ ψ d e := by
  have hl : Tendsto (fun n => ∫ w, full a (p n) (q n) (j n) (k n) u v w ∂clock (P.restrict A) s t)
      atTop (𝓝 (∫ w, full a φ ψ d e u v w ∂clock (P.restrict A) s t)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (full_int hx hy ha (hp.plus n) (hq.plus n) (hj.bound n) (hk.bound n) hs).mono_measure (clock_le (Measure.restrict_le_self (s := A))) |>.aestronglyMeasurable)
      (((totals_int_segment hx hy hs).mono_measure (clock_le Measure.restrict_le_self)).const_mul (factor a B+B)) ?_ ?_
    · intro n
      apply ae_mono (clock_le Measure.restrict_le_self)
      filter_upwards [hx.slices hs,hy.slices hs] with w hh hg
      rw [Real.norm_eq_abs]
      exact force_bound ha (hp.plus n) (hq.plus n) (hj.bound n) (hk.bound n) hh.slice hg.slice
    · apply ae_mono (clock_le Measure.restrict_le_self)
      filter_upwards [hx.slices hs,hy.slices hs] with w hh hg
      exact force_limit ha hp hq hj hk hh.slice hg.slice
  exact tendsto_nhds_unique (((obs_converges_on A hx hy hp hq (hs.trans hst)).sub
    (obs_converges_on A hx hy hp hq hs)).congr' (.of_forall h)) hl


theorem fixed_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Smooth φ) (hψ : Smooth ψ)
    (hn : ∀ y, 0 ≤ φ y) (hm : ∀ y, 0 ≤ ψ y) (hs : 0 ≤ s) (hst : s ≤ t) :
    Formula (P.restrict A) X Y u v a s t φ ψ (halfLap φ) (halfLap ψ) := by
  obtain ⟨B,p,hp,hj,h₁⟩ := fixed_sequence hφ hn
  obtain ⟨C,q,hq,hk,h₂⟩ := fixed_sequence hψ hm
  have h₃ := hp.mono (le_max_left _ C)
  have h₄ := hq.mono (le_max_right B _)
  have h₅ := hj.mono (le_max_left _ C)
  have h₆ := hk.mono (le_max_right B _)
  exact limit_on A hx hy (zero_lt_one.trans ha.1) h₃ h₄ h₅ h₆ hs hst fun n =>
    compact_on hA hx hy ha (h₁ n) (h₂ n) (h₃.plus n) (h₄.plus n) (h₅.bound n) (h₆.bound n) hs hst

end StableHeat.SPDE.Dynkin

