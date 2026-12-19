import checks.MassWeightedRate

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


def chargeConst (a C : ℝ) := C^(a-1)+(1+C)^a
def netSlope (a k : ℝ) (φ f g : ℝ → ℝ) :=
  (inclined a k φ g g - inclined a k φ f g)/k
def netRate (a : ℝ) (φ f g : ℝ → ℝ) :=
  rateAt a φ f g - rateAt a φ g g

lemma sameSlice (hg : Slice g) : Scene g g := ⟨hg,hg,Eventually.of_forall fun _ => le_rfl⟩

variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma slopeAt_bound (hk : k ∈ Ioc (0:ℝ) 1) :
    |slopeAt a k φ f g| ≤ chargeConst a C * total f := by
  have hm := massTest_mem hk.1 S.high.pos
  have hn : baseline a φ g ∈ Icc 0 (C^(a-1)) := seen_bound S ha hφ hb
  have hx := fade (mul_nonneg hk.1.le S.high.pos)
  have hy := fade (S.low.pair_nn hφ.nn)
  have hi := dPower_budget S ha hφ hb hk
  have hp := integral_nonneg_of_ae hi.nn
  rw [slopeAt_eq S ha hφ hb hk,chargeConst,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg hm.1 hn.1),mul_comm (C^(a-1))]
    exact mul_le_mul hm.2 hn.2 hn.1 S.high.pos
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hx.1 hy.1) hp)]
    exact (mul_le_of_le_one_left hp ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2)).trans hi.le

omit S ha hφ hb in
lemma netSlope_eq (a k : ℝ) (φ f g) :
    netSlope a k φ f g = slopeAt a k φ f g - slopeAt a k φ g g := by
  rw [netSlope,slopeAt,slopeAt,← sub_div]
  ring

lemma netSlope_bound (hk : k ∈ Ioc (0:ℝ) 1) :
    |netSlope a k φ f g| ≤ chargeConst a C * (total f+total g) := by
  rw [netSlope_eq,mul_add]
  exact (abs_sub _ _).trans (add_le_add (slopeAt_bound S ha hφ hb hk)
    (slopeAt_bound (sameSlice S.low) ha hφ hb hk))

lemma netSlope_limit :
    Tendsto (fun k => netSlope a k φ f g) (𝓝[>] (0:ℝ)) (𝓝 (netRate a φ f g)) := by
  simp only [netSlope_eq]
  exact (slopeAt_limit S ha hφ hb).sub (slopeAt_limit (sameSlice S.low) ha hφ hb)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.slopeAt_bound
#print axioms StableHeat.Growth.Dyadic.netSlope_eq
#print axioms StableHeat.Growth.Dyadic.netSlope_bound
#print axioms StableHeat.Growth.Dyadic.netSlope_limit

