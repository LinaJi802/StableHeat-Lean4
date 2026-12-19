import StableHeat.Atoms.Flow
import StableHeat.Statement.Absorption

/-! The exact heat flow with killing between successive effective marks.
The hypothesis on the open interval allows a jump at its right endpoint. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem cutoff_flow (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    ∀ᵐ w ∂P, ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, s < t →
      (∀ p : Mark, N.N w {p} ≠ 0 → p.1 ∈ Ioo s t →
        cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2 ≤ d) →
      (∀ x, cutoffDensity N μ d t.toNNReal w x =
        exp (-Cut.kill a d * (t-s)) *
          diffuseMeasure (cutoffPath N μ d s.toNNReal w : Measure ℝ) (t-s) x) ∧
      ((∀ p : Mark, N.N w {p} ≠ 0 → p.1 = t →
        cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2 ≤ d) →
        (cutoffPath N μ d t.toNNReal w : Measure ℝ) =
          volume.withDensity (fun x => ENNReal.ofReal (exp (-Cut.kill a d * (t-s)) *
            diffuseMeasure (cutoffPath N μ d s.toNNReal w : Measure ℝ) (t-s) x))) := by
  filter_upwards [N.extend.reads,N.extend.config_law.quasiMeasurePreserving.ae (Cut.good ha hd μ)]
    with w hw h s hs t ht he
  have ha' := zero_lt_one.trans ha.1
  have ht' := hs.trans_lt ht
  change Cloud.N (N.extend.config w) = N.N w at hw
  have hp (p : Mark) (h' : p ∈ h.points t) : N.N w {p} ≠ 0 ∧
      d < cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2 := by
    have hb := (h.mem.mp h').1.2
    rw [h.bill_eq ha' hd.le (h.has_atom h'),ENNReal.ofReal_pos,Cut.J_pos] at hb
    unfold cutoffDensity
    rw [Real.coe_toNNReal _ (h.supported h').1.le]
    exact ⟨by rw [← hw]; exact h.has_atom h',hb⟩
  have hl : ∀ p ∈ h.points t, p.1 < t → p.1 ≤ s := by
    intro p h' hpt
    exact le_of_not_gt fun hps => (hp p h').2.not_ge (he p (hp p h').1 ⟨hps,hpt⟩)
  have hv (x) : cutoffDensity N μ d t.toNNReal w x = exp (-Cut.kill a d * (t-s)) *
      diffuseMeasure (cutoffPath N μ d s.toNNReal w : Measure ℝ) (t-s) x := by
    unfold cutoffDensity cutoffPath
    rw [Real.coe_toNNReal _ ht'.le,Real.coe_toNNReal _ hs,diffuseMeasure_eq,← Physical.M_eq]
    exact h.density_flow ha' hd.le hs ht hl x
  refine ⟨hv,fun he' => ?_⟩
  simp_rw [← hv]
  unfold cutoffPath cutoffDensity
  rw [Real.coe_toNNReal _ ht'.le]
  exact h.off_effective ha' hd.le ht' fun p h' hp' =>
    (hp p h').2.not_ge (he' p (hp p h').1 hp')

end StableHeat.Statement

