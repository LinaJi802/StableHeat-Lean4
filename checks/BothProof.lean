import checks.BothStatement
import checks.GeometricProof
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

variable {a s τ T h x y L K δ : ℝ} {μ : State} {f g φ : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω}

lemma heat_eq (t x : ℝ) : heat t x = Heat.K t x := Statement.kernel_eq t x

lemma bar_eq (f : ℝ → ℝ) : bar f = Both.bar f := by
  simp only [bar,heat_eq]; rfl

lemma retained_iff : retained f g x ↔ Both.keep f g x := by
  simp only [retained,bar_eq]; rfl

lemma remaining_eq (ha : a ∈ Ioo (1:ℝ) 2) (f g : ℝ → ℝ) :
    remaining a f g = Both.Wj a f g := by
  classical
  simp only [remaining,retained_iff,bar_eq,heat_eq]
  split_ifs with h
  · rw [Both.Wj,show Both.sum f g = 0 from h,Real.zero_rpow (sub_ne_zero.mpr ha.1.ne),zero_mul]
  rfl

omit m in
lemma smallTotal_eq (ha : a ∈ Ioo (1:ℝ) 2) (K h) (u₀ v : Density Ω) (w : Site Ω) :
    smallTotal a K h u₀ v w = Both.restricted a K h (extendD u₀) (extendD v) w := by
  simp only [smallTotal,bar_eq,remaining_eq ha]
  rfl

theorem lemma29 : Lemma29.{u} := by
  intro a ha f hf φ hφ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy K hk ξ hξ
  obtain ⟨E⟩ := ground ha
  rw [(Statement.isProfile_iff ha).mp hf] at hφ ⊢
  rw [(normalized_iff ha E).mp hφ]
  obtain ⟨C,hC,h⟩ := Both.both ((dynamics_iff hn ha).mp hx) ((dynamics_iff hn ha).mp hy)
    ha E hτ T hk hξ
  refine ⟨C,hC,fun r hr => ?_⟩
  simp only [rho_agrees ha,geometric_eq ha E hx.2.2.1 hy.2.2.1 hr,smallTotal_eq ha]
  exact h r hr

end Manuscript

#print axioms Manuscript.remaining_eq
#print axioms Manuscript.lemma29

