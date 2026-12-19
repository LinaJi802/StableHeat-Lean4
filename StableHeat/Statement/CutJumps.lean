import StableHeat.Statement.Activity
import StableHeat.Atoms.Cut

/-! Complete list of jumps for the explicit regularization. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem cutoff_jumps (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    ∀ᵐ w ∂P,
      (∀ p : Mark, N.N w {p} ≠ 0 →
        (cutoffPath N μ d p.1.toNNReal w : Measure ℝ) =
          (preState (cutoffPath N μ d) p.1 w : Measure ℝ) +
            ENNReal.ofReal (max (cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2 - d) 0)
              • Measure.dirac p.2.1) ∧
      (∀ t > 0, (∀ p : Mark, p.1 = t → N.N w {p} = 0) →
        cutoffPath N μ d t.toNNReal w = preState (cutoffPath N μ d) t w) ∧
      (∀ T : ℝ, {t ∈ Ioc 0 T | cutoffPath N μ d t.toNNReal w ≠
        preState (cutoffPath N μ d) t w}.Finite) := by
  have h := N.extend.regular ha hd μ
  filter_upwards [h.at_atom,h.off_atoms,N.extend.toNoise.simple_marks,cutoff_activity N ha hd μ]
    with w hw ho hs hh
  have hm (p : Mark) (hp : N.N w {p} ≠ 0) :
      cutoffPath N μ d p.1.toNNReal w = Cut.place (preState (cutoffPath N μ d) p.1 w) p.2.1
        (max (cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2 - d) 0) := by
    have ht := (hs.atom hp).1.1
    unfold preState cutoffPath cutoffDensity
    rw [Real.coe_toNNReal _ ht.le]
    exact hw p hp
  have he (t : ℝ) (ht : 0 < t) (he : ∀ p : Mark, p.1 = t → N.N w {p} = 0) :
      cutoffPath N μ d t.toNNReal w = preState (cutoffPath N μ d) t w := by
    unfold preState cutoffPath
    rw [Real.coe_toNNReal _ ht.le]
    exact ho t ht he
  refine ⟨fun p hp => ?_,he,fun T => ?_⟩
  · rw [hm p hp,Cut.place_raw]
  apply ((hh T).image Prod.fst).subset
  rintro t ⟨ht,hne⟩
  have hv := mt (he t ht.1) hne
  push Not at hv
  obtain ⟨p,hp,hp'⟩ := hv
  subst t
  refine ⟨p,⟨hp',ht,?_⟩,rfl⟩
  by_contra! h0
  rw [hm p hp',max_eq_right (sub_nonpos.mpr h0),Cut.place_zero] at hne
  exact hne rfl

end StableHeat.Statement

