import StableHeat.Dynkin.Limits

/-! Nonnegative smooth tests without compact support. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {a s t B C : ℝ} {p : ℕ → ℝ → ℝ} {φ ψ : ℝ → ℝ}

lemma Approx.mono (h : Approx B p φ) (hc : B ≤ C) : Approx C p φ :=
  ⟨fun n => (h.bound n).mono hc,h.limit⟩

lemma Positive.mono (h : Positive B p φ) (hc : B ≤ C) : Positive C p φ :=
  ⟨h.toApprox.mono hc,h.nn⟩

lemma fixed_sequence (h : Smooth φ) (hn : ∀ y, 0 ≤ φ y) :
    ∃ B p, Positive B p φ ∧ Approx B (fun n => halfLap (p n)) (halfLap φ) ∧
      ∀ n, Test (p n) := by
  obtain ⟨B,hB,hb⟩ := h.localization
  let p := fun k : ℕ => cutoff ((k:ℝ)+1)*φ
  have ht k : Test (p k) := by
    have e := cutoff_test (R := (k:ℝ)+1) (by positivity)
    exact ⟨e.1.mul h.smooth,e.2.mul_right⟩
  refine ⟨B,p,⟨⟨fun k => ⟨(ht k).meas,fun y => (hb k y).1⟩,fun y => ?_⟩,
    fun k y => mul_nonneg (cutoff_nn _ _) (hn _)⟩,
    ⟨fun k => ⟨measurable_const.mul (ht k).lap_continuous.measurable,fun y => ?_⟩,
      fun y => ?_⟩,ht⟩
  · exact tendsto_const_nhds.congr' ((h.localized y).mono fun _ he => he.1.symm)
  · rw [halfLap,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (hb k y).2
  · exact tendsto_const_nhds.congr' ((h.localized y).mono fun _ he =>
      congrArg (fun x : ℝ => 1/2*x) he.2.symm)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ}
  {X Y : Path Ω} {μ η : State} {u v : Density Ω}

theorem fixed (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Smooth φ) (hψ : Smooth ψ)
    (hn : ∀ y, 0 ≤ φ y) (hm : ∀ y, 0 ≤ ψ y) (hs : 0 ≤ s) (hst : s ≤ t) :
    Formula P X Y u v a s t φ ψ (halfLap φ) (halfLap ψ) := by
  obtain ⟨B,p,hp,hj,h₁⟩ := fixed_sequence hφ hn
  obtain ⟨C,q,hq,hk,h₂⟩ := fixed_sequence hψ hm
  have h₃ := hp.mono (le_max_left _ C)
  have h₄ := hq.mono (le_max_right B _)
  have h₅ := hj.mono (le_max_left _ C)
  have h₆ := hk.mono (le_max_right B _)
  exact limit hx hy (zero_lt_one.trans ha.1) h₃ h₄ h₅ h₆ hs hst fun n =>
    compact hx hy ha (h₁ n) (h₂ n) (h₃.plus n) (h₄.plus n) (h₅.bound n) (h₆.bound n) hs hst

end StableHeat.SPDE.Dynkin
