import checks.MarkCutoff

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

theorem strip_budget (hu : Reading P ℱ u F) (hi : Budget P (fun w => ‖F w‖) C) :
    Budget (P.prod (strip T)) (uncurry (Joint.panel u)) C := by
  have hn : ∀ᵐ w ∂P, 0 ≤ᵐ[strip T] Joint.panel u w := by
    filter_upwards [hu.represents,hu.pos] with w hw hp
    filter_upwards [hw,hp] with z he hz
    exact hz.trans_eq he.symm
  have hm := Joint.mpanel hu.pred
  refine Budget.prod hm ?_ hi ?_
  · exact (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr hn
  filter_upwards [hn,hu.represents] with w hw he
  refine ⟨hw,(L1.integrable_coeFn (F w)).congr he.symm,?_⟩
  rw [L1.norm_eq_integral_norm]
  exact integral_mono_ae ((L1.integrable_coeFn _).congr he.symm)
    (L1.integrable_coeFn _).norm (he.mono fun z hz => hz.trans_le (le_abs_self _))

theorem missing_energy (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hi : Budget P (fun w => ‖F w‖) C) :
    Budget (P.prod (StableHeat.intensity a)) (squareField (segmentField (missing a d φ u) 0 T))
      (Cut.err a d * c^2 * C) := by
  have hm := missing_known a d hφ hu.pred
  have hk : Measurable (squareField (segmentField (missing a d φ u) 0 T)) :=
    (hm.segment 0 T).meas.pow_const 2
  have hb' := (strip_budget hu hi).scale (mul_nonneg (Cut.err_pos ha hd).le (sq_nonneg c))
  refine Budget.of_cap hk (ae_of_all _ fun _ => sq_nonneg _) hb'.pos
    (le_trans ?_ hb'.cap)
  have he : Measurable (fun w => Cut.err a d*c^2*uncurry (Joint.panel u) w) := (measurable_const (a := Cut.err a d * c^2)).mul (Joint.mpanel hu.pred)
  rw [lintegral_prod _ hk.ennreal_ofReal.aemeasurable,lintegral_prod _ he.ennreal_ofReal.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hu.represents,hu.pos] with w hw hp
  change (∫⁻ p, ENNReal.ofReal (segmentField (missing a d φ u) 0 T w p ^ 2)
    ∂StableHeat.intensity a) ≤ _
  rw [markSquare_strip a T hm w]
  refine lintegral_mono_ae ?_
  filter_upwards [hw,hp] with z hz hn
  exact missing_bound ha hd hb w (hn.trans_eq hz.symm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.strip_budget
#print axioms Manuscript.Mesh.missing_energy

