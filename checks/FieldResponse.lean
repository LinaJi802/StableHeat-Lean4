import checks.StripPrimitive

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

def response (T : ℝ) (μ : SPDE.State) (u : SPDE.Density Ω) (φ : ℝ → ℝ)
    (I : ℝ → Ω → ℝ) (t : ℝ) (w : Ω) :=
  eval μ φ + 1/2 * alongStrip (lap φ) (min t T) (Joint.panel u w) + I t w

lemma alongStrip_adapted (hu : SPDE.Predictable ℱ u) (hm : Measurable ψ) (t) :
    Measurable[ℱ t] fun w => alongStrip ψ t (Joint.panel u w) := by
  have hk := known_panel hu t
  let _ := ℱ t
  have hp := (hk.mul (hm.comp measurable_snd.snd)).stronglyMeasurable
  have he : (fun w => alongStrip ψ t (Joint.panel u w)) = fun w =>
      ∫ z, beforeTime t (Joint.panel u w) z * ψ z.2 ∂strip t := by
    funext w
    refine integral_congr_ae ?_
    filter_upwards [strip_ae t] with z hz
    rw [beforeTime,indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.1 ≤ t} from hz.1.2)]
  rw [he]
  exact hp.integral_prod_right'.measurable

lemma response_adapted (hu : SPDE.Predictable ℱ u) (hi : IntegralOn N D₁ T I)
    (μ : SPDE.State) (hφ : SPDE.Test φ) (ht : t ∈ Icc (0:ℝ) T) :
    Measurable[ℱ t] (response T μ u φ I t) := by
  unfold response
  rw [min_eq_left ht.2]
  exact (measurable_const.add (measurable_const.mul
    (alongStrip_adapted hu hφ.lap_continuous.measurable t))).add (hi.adapted _ ht)

omit m in
lemma response_cadlag {w : Ω} (hf : Integrable (Joint.panel u w) (strip T)) (hT : 0 ≤ T)
    (μ : SPDE.State) (hφ : SPDE.Test φ) (hi : IsCadlag (fun t => I (max t 0) w)) :
    IsCadlag (fun t => response T μ u φ I (max t 0) w) := by
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  have he : Continuous (fun t => alongStrip (lap φ) (min (max t 0) T) (Joint.panel u w)) :=
    (alongStrip_cont hf hφ.lap_continuous.measurable hb).comp_continuous
      ((continuous_id.max continuous_const).min continuous_const)
      fun _ => ⟨le_min (le_max_right _ _) hT,min_le_right _ _⟩
  exact (IsCadlag.const (c := eval μ φ)).add
    (he.const_mul (1/2:ℝ)).isCadlag |>.add hi

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.alongStrip_adapted
#print axioms Manuscript.Mesh.response_adapted
#print axioms Manuscript.Mesh.response_cadlag

