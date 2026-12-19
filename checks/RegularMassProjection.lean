import checks.RegularMassIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

def wealth (R : Rain a P ℱ) (d : ℝ) (μ : SPDE.State) (t : ℝ) (w : Ω) :=
  mass (R.path d μ t w)

lemma wealth_int (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (ht : 0 ≤ t) : Integrable (wealth R d μ t) P := by
  have h := R.regular ha hd μ
  have hi := (h.equation 0 le_rfl t ht _ smooth_global_one).centered.1
  apply (hi.add (integrable_const (μ := P) (mass μ))).congr
  filter_upwards [h.initial] with w hw
  change output _ _ _ _ _ + _ = _
  rw [output_mass,hw,sub_add_cancel]
  rfl

lemma wealth_project (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hs : 0 ≤ s) (hst : s ≤ t) (he : MeasurableSet[ℱ s] E) :
    (∫ w in E, wealth R d μ t w ∂P) = ∫ w in E, wealth R d μ s w ∂P := by
  have h := R.regular ha hd μ
  have hi := (h.equation s hs t hst _ smooth_global_one).centered.2 E he
  have hh (w) : output (R.path d μ) (fun _ => 1) s t w =
      wealth R d μ t w - wealth R d μ s w := by
    simp [output,drift,lap,eval_one,wealth,show ∀ ν : SPDE.State, SPDE.eval ν (fun _ => 0) = 0 by
      simp [SPDE.eval]]
  simp_rw [hh] at hi
  rwa [integral_sub (wealth_int R ha hd μ (hs.trans hst)).integrableOn
    (wealth_int R ha hd μ hs).integrableOn,sub_eq_zero] at hi

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.wealth
#print axioms Manuscript.Mesh.wealth_int
#print axioms Manuscript.Mesh.wealth_project

