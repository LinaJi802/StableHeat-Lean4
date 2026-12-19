import checks.PairedIntegrals

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}
variable [IsProbabilityMeasure P]

theorem upper (R : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : State) :
    Upper a d P 𝓕 R.N μ ((build a).process R.N μ d) ((build a).field R.N μ d) := by
  intro T hT φ hs hk
  have hf : SPDE.Test φ := ⟨hs,hk⟩
  constructor
  · obtain ⟨I,J,_,hi,hj,_,he,_⟩ := Mesh.cutoff_paths R.extend ha hd μ hT hf
    refine ⟨I,J,(pair_iff R).mpr ⟨hi,hj⟩,?_⟩
    filter_upwards [he] with w hw t ht
    change SPDE.eval (R.extend.path d μ (t.toNNReal : ℝ) w) φ = SPDE.eval μ φ +
      1/2 * (∫ s in Ioc (0:ℝ) t, SPDE.eval (R.extend.path d μ s.toNNReal w)
        (deriv (deriv φ))) + I t w
    rw [Real.coe_toNNReal _ ht,HalfLine.restrict_test]
    exact hw t ht
  intro I J hp
  obtain ⟨hi,hj⟩ := (pair_iff R).mp hp
  have hb := Mesh.sample_cutoff_bound R.extend ha hd μ hT hf.meas
    (HalfLine.supNorm_bound hf) hi hj
  refine ⟨hb.int,hb.le.trans_eq ?_⟩
  change 4 * C a * size φ ^ 2 * T * (μ.mass : ℝ) * d ^ (2-a) =
    4 * (C a * size φ ^ 2 * T * (μ.mass : ℝ) * d ^ (2-a))
  ring

theorem strict (R : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hμ : μ ≠ 0) :
    Strict a d P 𝓕 R.N μ ((build a).process R.N μ d) ((build a).field R.N μ d) := by
  obtain ⟨T,hT,n,h⟩ := Mesh.strict_window_excess R.extend ha hd hμ
  have hf := Mesh.win_valid n
  refine ⟨T,hT,Mesh.winTest n,hf.1,hf.2,fun x => (Mesh.win_bounds n x).1,
    Mesh.win_norm n,(upper R ha hd μ T (zero_le_one.trans hT.1) _ hf.1 hf.2).1,?_⟩
  intro I J hp
  obtain ⟨hi,hj⟩ := (pair_iff R).mp hp
  exact h I J hi hj

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.upper
#print axioms Manuscript.Replacement.strict

