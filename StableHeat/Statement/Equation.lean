import StableHeat.Statement.Initial
import StableHeat.HalfLine.Solution

/-!
# Definition 1.1 without a prescribed version of the stochastic integral

Only the values of the compensated integral at deterministic times are used
as hypotheses. The initial condition and a càdlàg version satisfying the
equation simultaneously at every time are consequences.
-/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ : FiniteMeasure ℝ} {X : Process Ω} {u : SpaceDensity Ω}

theorem intensity_eq (a : ℝ) :
    intensity a = (volume.restrict (Ioi (0:ℝ))).prod (volume.prod
      ((volume.restrict (Ioi (0:ℝ))).withDensity
        fun z => ENNReal.ofReal (a*(a-1)/Gamma (2-a) * z^(-1-a)))) := rfl

/-- Left side of (spde) minus the initial and drift terms. -/
def residual (μ : FiniteMeasure ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (φ : ℝ → ℝ) (t : ℝ≥0) (w : Ω) :=
  (∫ y, φ y ∂(X t w : Measure ℝ)) - (∫ y, φ y ∂(μ : Measure ℝ)) -
    (1/2:ℝ) * ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)

open scoped ContDiff in
def Equation (N : Rain a P 𝓖) (μ : FiniteMeasure ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  Adapted 𝓖 X ∧ (∀ᵐ w ∂P, IsCadlag (fun t => X t w)) ∧
  (∀ s w y, 0 ≤ u s w y) ∧
  Measurable[𝓖.predictable.prod inferInstance] (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) ∧
  (∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    (X p.2.toNNReal p.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (u p.2.toNNReal p.1 y)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : ℝ≥0,
    Compensated N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * u p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0) (residual μ X φ t)

omit m in
lemma residual_cadlag {w : Ω} (hc : IsCadlag (fun t => X t w)) {φ : ℝ → ℝ} (hf : Test φ) :
    IsCadlag (fun t => residual μ X φ t w) := by
  have hd := Paper.drift_continuous (X := fun r : ℝ => X r.toNNReal)
    (w := w) (cadlag_iff.mp hc) hf
  have hi : IsCadlag (fun t : ℝ≥0 =>
      drift (fun r => X r.toNNReal) φ w 0 t) := by
    simpa only [max_eq_left (NNReal.coe_nonneg _)] using cadlag_down hd.isCadlag
  exact ((hc.continuous_comp hf.eval_cont).sub (IsCadlag.const (c := eval μ φ))).sub hi

variable [IsProbabilityMeasure P]

theorem Equation.initial (h : Equation N μ X u) : ∀ᵐ w ∂P, X 0 w = μ := by
  refine initial_ae fun φ hf => ?_
  have hi : Compensated N 0 (fun _ _ => 0) (residual μ X φ 0) := by
    simpa using h.2.2.2.2.2 φ hf.1 hf.2 0
  have hz : Compensated N 0 (fun _ _ => 0) (fun _ => 0) :=
    compensated_iff.mpr ((Poisson.LocalIntegral.zero _ _ _).prob le_rfl)
  filter_upwards [hi.unique hz] with w hw
  simpa [residual,eval,sub_eq_zero] using hw

theorem equation_iff : Equation N μ X u ↔ Solves N μ X u := by
  constructor
  · intro h
    have h₀ := h.initial
    obtain ⟨ha,hc,hn,hp,hr,he⟩ := h
    refine ⟨ha,hc,h₀,hn,hp,hr,fun φ hf =>
      ⟨residual μ X φ,hc.mono (fun _ hw => residual_cadlag hw hf),he φ hf.1 hf.2,?_⟩⟩
    exact ae_of_all _ fun w t => by unfold residual eval; ring
  · intro h
    refine ⟨h.adapted,h.cadlag,h.nonneg,h.predictable,h.represents,fun φ hf hk t => ?_⟩
    obtain ⟨I,_,hi,he⟩ := h.equation φ ⟨hf,hk⟩
    apply compensated_iff.mpr
    apply ((compensated_iff.mp (hi t)).toLocal.congr (Y := residual μ X φ t) ?_).prob t.coe_nonneg
    filter_upwards [he] with w hw
    have h' := hw t
    unfold residual
    unfold eval at h'
    rw [h']
    ring

end StableHeat.Statement
