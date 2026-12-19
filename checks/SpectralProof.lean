import checks.SpectralStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


variable {a : ℝ} {g v : ℝ → ℝ}

lemma lambda_agrees (ha : a ∈ Ioo (1:ℝ) 2) : Λ a = Lambda a :=
  Statement.eigenvalue_eq ha

lemma rho_agrees (ha : a ∈ Ioo (1:ℝ) 2) : rho a = ρ a (Lambda a) := by
  rw [rho,lambda_agrees ha]; rfl

lemma rate_agrees (ha : a ∈ Ioo (1:ℝ) 2) : rate a = q a (Lambda a) := by
  rw [rate,rho_agrees ha]; rfl

lemma unit_iff : UnitVector g v ↔ Form.H1 g v ∧ Form.normSq g = 1 := by
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,
    fun h => ⟨h.1.f_mem,h.1.v_mem,h.1.weak,h.2⟩⟩

lemma energy_eq : energy a (F a) g v = Form.cost (W a) g v := by
  simp only [energy,sq_abs]
  rfl

lemma least_simple (ha : a ∈ Ioo (1:ℝ) 2) : LowestSimple a (F a) := by
  refine ⟨(variational ha).2,?_⟩
  obtain ⟨g,v,hg,hn,he,hp,hc,hs⟩ := (ground_simple ha).2
  rw [lambda_agrees ha]
  refine ⟨g,v,unit_iff.mpr ⟨hg,hn⟩,energy_eq.trans he,hp,hc,?_⟩
  intro f w h hw
  obtain ⟨hf,hn'⟩ := unit_iff.mp h
  exact hs f w hf hn' (energy_eq.symm.trans hw)

lemma positive_point (ha : a ∈ Ioo (1:ℝ) 2) (L : ℝ) (hL : 0 ≤ L) :
    Point a L (Heat.pointV a L) ∧ FiniteTerms a (Heat.pointV a L) ∧
    ∀ U, Point a L U → ∀ t > 0, U t = Heat.pointV a L t := by
  have h := Statement.pointSource_iff.mpr (Heat.point_mild ha hL)
  exact ⟨h,fun _ ht => h.integrable ha hL ht,fun _ hu _ ht =>
    Statement.PointSource.unique hu h ha hL ht⟩

theorem proposition23 : Proposition23 := by
  refine ⟨spectral.2.1.congr (fun _ h => lambda_agrees h),?_,?_⟩
  · intro a ha b hb h
    rw [lambda_agrees ha,lambda_agrees hb]
    exact spectral.2.2 ha hb h
  intro a ha
  have H := spectral.1 a ha
  refine ⟨Heat.pointV a,F a,positive_point ha,H.scaling,?_,
    (Statement.isProfile_iff ha).mpr rfl,fun _ h => (Statement.isProfile_iff ha).mp h,
    H.positive,H.even,H.decreasing,H.smooth,H.lower_bound,
    fun d h => H.upper_bound d h.1 h.2,H.ode,least_simple ha,?_,?_⟩
  · intro x
    apply (H.from_dirac x).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [Heat.measureV_point a hL.le]
  · rw [rho_agrees ha,rate_agrees ha]
    exact H.exponents
  · rw [rate_agrees ha]
    exact H.deficit

end Manuscript

#print axioms Manuscript.least_simple
#print axioms Manuscript.positive_point
#print axioms Manuscript.proposition23

