import checks.FixedScaleStatement
import checks.CorrectedEstimate
import checks.PointWindowBounds
import checks.PointWindowScale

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

theorem fixed_window (H : Mesh.ShortWindow a μ T) (hd : 0 < d)
    (hsmall : 240*d ≤ Mesh.sigma a d T μ) {n : ℕ} (hn : Mesh.CoversBoth n T μ) :
    FixedGap.{u} (build a) a d T μ (Mesh.winTest n) := by
  intro Ω m P hP 𝓕 N h
  let R := bundle h
  have hf := Mesh.win_valid n
  have hu := upper R H.range hd μ T H.time.1.le _ hf.1 hf.2
  refine ⟨hu.1,fun I J hp => ?_⟩
  obtain ⟨hi,hj⟩ := (pair_iff R).mp hp
  have hm := hu.2 _ _ hp
  have hh : Mesh.sigma a d T μ ^ 2 = printed a d T μ (Mesh.winTest n) :=
    Mesh.sigma_window_eq H hd n
  exact ⟨hm.1,(sq_pos_of_pos (Mesh.sigma_pos H hd)).trans_eq hh,
    Mesh.window_excess R.extend H hd hsmall hn hi hj,hm.2⟩

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.fixed_window

