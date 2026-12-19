import StableHeat.Compare.Interval
import StableHeat.Critical

/-! Proposition 4.4. Both solutions use the same filtration and the same Poisson random measure. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


theorem separated_runs (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ (d e : ℕ → ℝ) (R : Run a μ d) (S : Run a μ e),
      0 < (Q a).real {w | mass (R.state (7/4) w) ≠ mass (S.state (7/4) w)} ∧
      0 < ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
  obtain ⟨d,e,R,S,h⟩ := gaps ha hl hμ (critical_spec.growth_range ha hl).2
  exact ⟨d,e,R,S,h,integrated R S h⟩

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    SeparatedAt.{0} a μ := by
  obtain ⟨d,e,R,S,_,h⟩ := separated_runs ha hl hμ
  exact ⟨Room a,inferInstance,Q a,inferInstance,F a,rain a,R.state,S.state,
    R.field,S.field,R.solution,S.solution,h⟩

end StableHeat.Joint

namespace StableHeat.SPDE
open MeasureTheory Set
universe u
variable {a : ℝ} {μ : State}

lemma SeparatedAt.not_unique (h : SeparatedAt.{u} a μ) : ¬ UniqueAt.{u} a μ := by
  rintro hu
  obtain ⟨Ω,m,P,hp,ℱ,N,X,Y,u,v,hx,hy,h⟩ := h
  have he := hu N hx hy
  have hi : (∫ s in Icc (1:ℝ) 3, P.real {w | X s w ≠ Y s w}) = ∫ _ in Icc (1:ℝ) 3, (0:ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (ae_iff.mp (he.mono (fun w hw => hw s (zero_le_one.trans hs.1))))
  rw [hi] at h
  simp at h

end StableHeat.SPDE
