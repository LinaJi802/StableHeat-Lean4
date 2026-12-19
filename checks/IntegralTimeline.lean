import checks.LimitMoment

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

def instant (T : ℝ) (I : ℝ → Ω → ℝ) (t : ℝ) := I (min T (max t 0))

def integralPath (T : ℝ) (I : ℝ → Ω → ℝ) (w : Ω) :=
  timePack T (recoverTime T (instant T I) w)

omit m in
lemma instant_same (ht : t ∈ Icc (0:ℝ) T) (I : ℝ → Ω → ℝ) :
    instant T I t = I t := by
  rw [instant,max_eq_left ht.1,min_eq_right ht.2]

lemma integralPath_meas (hT : 0 ≤ T) (hi : IntegralOn N D₁ T I) :
    Measurable (integralPath T I) := by
  apply timePack_meas
  apply recoverTime_meas
  intro t
  exact (hi.adapted _ ⟨le_min hT (le_max_right _ _),min_le_left _ _⟩).mono
    (ℱ.le _) le_rfl

lemma integralPath_ae (hT : 0 ≤ T) (hi : IntegralOn N D₁ T I) :
    ∀ᵐ w ∂P, ⇑(integralPath T I w) =ᵐ[spanTime T] fun t => I t w := by
  filter_upwards [hi.cadlag] with w hc
  have he : recoverTime T (instant T I) w =ᵐ[spanTime T] fun t => I t w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hq (n) : I (rightGrid T n t) w = instant T I (rightGrid T n t) w :=
      congrFun (instant_same (rightBin_mem hT n _) I).symm w
    exact ((rightGrid_cadlag (u := fun r => I r w) hc ht).congr'
      (Eventually.of_forall hq)).liminf_eq
  exact (timePack_coe ((cadlag_mem (u := fun r => I r w) hc T).congr he.symm)).trans he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.instant_same
#print axioms Manuscript.Mesh.integralPath_meas
#print axioms Manuscript.Mesh.integralPath_ae

