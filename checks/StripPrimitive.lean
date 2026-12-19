import checks.WindowStochastic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

def alongStrip (ψ : ℝ → ℝ) (t : ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫ z, f z * ψ z.2 ∂strip t

lemma strip_int (hf : Integrable f (strip T)) (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c) :
    Integrable (fun z => f z * ψ z.2) (strip T) :=
  hf.mul_bdd (hm.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z.2))

lemma strip_smaller (ht : t ≤ T) : strip t ≤ strip T :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) le_rfl

lemma alongStrip_eq (hf : Integrable f (strip T)) (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c)
    (ht : t ≤ T) : alongStrip ψ t f =
    ∫ r in Ioc (0:ℝ) t, SPDE.pair (fun x => f (r,x)) ψ :=
  integral_prod _ ((strip_int hf hm hb).mono_measure (strip_smaller ht))

lemma alongStrip_cont (hf : Integrable f (strip T)) (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c) :
    ContinuousOn (fun t => alongStrip ψ t f) (Icc (0:ℝ) T) := by
  have h := (strip_int hf hm hb).integral_prod_left
  have hi := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h)
  exact hi.congr (fun _ ht => alongStrip_eq hf hm hb ht.2)

lemma alongStrip_bound (hf : Integrable f (strip T)) (hn : ∀ z, 0 ≤ f z)
    (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c) (ht : t ≤ T) :
    |alongStrip ψ t f| ≤ c * ∫ z, f z ∂strip T := by
  have hc := (abs_nonneg _).trans (hb 0)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((strip_int hf hm hb).mono_measure (strip_smaller ht)).abs
      ((hf.const_mul c).mono_measure (strip_smaller ht)) ?_).trans ?_)
  · intro z
    change |f z * ψ z.2| ≤ c * f z
    rw [abs_mul,abs_of_nonneg (hn z),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) (hn _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure (strip_smaller ht) (ae_of_all _ hn) hf) hc

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.strip_smaller
#print axioms Manuscript.Mesh.alongStrip_eq
#print axioms Manuscript.Mesh.alongStrip_cont
#print axioms Manuscript.Mesh.alongStrip_bound

