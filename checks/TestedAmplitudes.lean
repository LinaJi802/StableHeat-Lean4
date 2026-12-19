import checks.PowerOnStrip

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

def amplitude (a : ℝ) (φ : ℝ → ℝ) (u : SPDE.Density Ω) :=
  weightedRoot a u (fun _ => φ)

def ampGap (a : ℝ) (φ : ℝ → ℝ) (u V : SPDE.Density Ω) : SPDE.Density Ω :=
  fun t w x => amplitude a φ u t w x - amplitude a φ V t w x

lemma amplitude_pred (a) (hφ : Measurable φ) (hu : SPDE.Predictable ℱ u) :
    SPDE.Predictable ℱ (amplitude a φ u) :=
  weightedRoot_pred a hu (hφ.comp measurable_snd)

lemma ampGap_pred (a) (hφ : Measurable φ) (hu : SPDE.Predictable ℱ u)
    (hv : SPDE.Predictable ℱ V) : SPDE.Predictable ℱ (ampGap a φ u V) := by
  let _ := SPDE.pred ℱ
  have h := amplitude_pred a hφ hu
  have k := amplitude_pred a hφ hv
  unfold SPDE.Predictable at h k
  exact h.sub k

omit m in
lemma gap_le (ha : 1 < a) (hb : ∀ y, |φ y| ≤ c)
    (w : Ω) (hz : 0 ≤ Joint.panel u w z) (hv : 0 ≤ Joint.panel V w z) :
    |Joint.panel (ampGap a φ u V) w z|^a ≤
    c^a * |Joint.panel u w z - Joint.panel V w z| := by
  change |φ z.2 * root a (u z.1 w z.2) - φ z.2 * root a (V z.1 w z.2)|^a ≤ _
  rw [← mul_sub,abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul (rpow_le_rpow (abs_nonneg _) (hb _) (zero_le_one.trans ha.le))
    (Jump.coeff_le ha hz hv) (Jump.coeff_nn _ _ _)
    (rpow_nonneg ((abs_nonneg _).trans (hb z.2)) _)

omit m in
lemma amplitude_zero (ha : 0 < a) (φ : ℝ → ℝ) :
    amplitude a φ (0 : SPDE.Density Ω) = 0 := by
  ext t w x
  change φ x * (0:ℝ)^(1/a) = 0
  rw [Real.zero_rpow (by positivity : 1/a ≠ 0),mul_zero]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.amplitude_pred
#print axioms Manuscript.Mesh.ampGap_pred
#print axioms Manuscript.Mesh.gap_le
#print axioms Manuscript.Mesh.amplitude_zero

