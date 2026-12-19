import checks.EquationPart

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

lemma Represents.pair (h : Represents P u F) (hm : Measurable φ) (hb : ∀ y, |φ y| ≤ c) :
    ∀ᵐ w ∂P, ⇑(Mesh.pair φ (F w)) =ᵐ[spanTime T] fun t => SPDE.pair (u t w) φ := by
  filter_upwards [h] with w hw
  refine (pair_ae _ hm hb).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hw] with t ht
  exact integral_congr_ae (ht.mono fun _ he => congrArg (· * _) he.symm)

lemma path_pair (h : Represents P u F) (hp : Paper.Process P ℱ μ Z u)
    (hm : Measurable φ) (hb : ∀ y, |φ y| ≤ c) :
    ∀ᵐ w ∂P, ⇑(Mesh.pair φ (F w)) =ᵐ[spanTime T] fun t => eval (Z t w) φ := by
  filter_upwards [h.pair hm hb,Measure.ae_ae_of_ae_prod hp.represents] with w hw hr
  refine hw.trans ?_
  filter_upwards [ae_mono (Measure.restrict_mono_set volume
    (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ h => h.1)) hr] with t ht
  have he : SPDE.Represents (Z t w) (u t w) :=
    ⟨hp.predictable.space _ _,hp.nonneg _ _,ht⟩
  exact (he.eval φ).symm

theorem path_diff (h : Represents P u F) (hp : Paper.Process P ℱ μ Z u)
    (hφ : SPDE.Test φ)
    (he : ∀ᵐ w ∂P, ∀ t ≥ 0, eval (Z t w) φ = eval μ φ +
        (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, eval (Z r w) (lap φ)) + I t w) :
    ∀ᵐ w ∂P, ⇑(profileDiff μ φ (F w)) =ᵐ[spanTime T] fun t => I t w := by
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  filter_upwards [he,path_pair h hp hφ.meas (HalfLine.supNorm_bound hφ),
    path_pair h hp hφ.lap_continuous.measurable hb] with w hw h₁ h₂
  refine (profileDiff_ae μ _ h₁ h₂).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [hw t ht.1.le]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Represents.pair
#print axioms Manuscript.Mesh.path_pair
#print axioms Manuscript.Mesh.path_diff

