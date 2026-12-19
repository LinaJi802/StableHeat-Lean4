import checks.BoundedMassTest

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


def inclined (a k : ℝ) (φ f g : ℝ → ℝ) :=
  Dynkin.force a (fun _ => k) φ (fun _ => 0) (fun _ => 0) f g

def baseline (a : ℝ) (φ g : ℝ → ℝ) := exp (-pair g φ)*ownTerm a φ g

def slopeAt (a k : ℝ) (φ f g : ℝ → ℝ) :=
  (baseline a φ g - inclined a k φ f g)/k

def rateAt (a : ℝ) (φ f g : ℝ → ℝ) :=
  total f * baseline a φ g - exp (-pair g φ)*(∫ x, dValue a φ f g x)

lemma inclined_eq (a k : ℝ) (φ f g : ℝ → ℝ) :
    inclined a k φ f g =
      exp (-(k*total f))*exp (-pair g φ)*Dynkin.energy a (fun _ => k) φ f g := by
  have he : pair f (fun _ => k) = k*total f := by
    rw [pair,integral_mul_const,mul_comm]
    rfl
  simp only [inclined,Dynkin.force,Dynkin.weight,Dynkin.rate,he,neg_add,exp_add]
  simp [pair]


variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma slopeAt_eq (hk : k ∈ Ioc (0:ℝ) 1) :
    slopeAt a k φ f g = massTest k (total f) * baseline a φ g -
      exp (-(k*total f))*exp (-pair g φ)*(∫ x, dPower a k φ f g x) := by
  rw [slopeAt,inclined_eq,energy_expand S ha hφ hb hk,massTest,baseline]
  have hh := hk.1.ne'
  field_simp
  ring

lemma slopeAt_limit :
    Tendsto (fun k => slopeAt a k φ f g) (𝓝[>] (0:ℝ)) (𝓝 (rateAt a φ f g)) := by
  have hd : Tendsto (fun k : ℝ => exp (-(k*total f))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((show Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).mul_const (total f)).neg.rexp)
  have hi := ((massTest_limit (total f)).mul_const (baseline a φ g)).sub
    ((hd.mul_const (exp (-pair g φ))).mul (dPower_limit S ha hφ hb))
  rw [one_mul] at hi
  refine hi.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with k hk
  exact (slopeAt_eq S ha hφ hb hk).symm

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.inclined_eq
#print axioms StableHeat.Growth.Dyadic.slopeAt_eq
#print axioms StableHeat.Growth.Dyadic.slopeAt_limit

