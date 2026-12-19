import checks.SecantOfPower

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

def dPower (a k : ℝ) (φ f g : ℝ → ℝ) (x : ℝ) :=
  powerSlope a k (f x) (g x) (φ x)

def dValue (a : ℝ) (φ f g : ℝ → ℝ) (x : ℝ) :=
  powerRate a (f x) (g x) (φ x)

variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma dPower_budget (hk : k ∈ Ioc (0:ℝ) 1) :
    Budget volume (dPower a k φ f g) ((1+C)^a * total f) := by
  have hm : Measurable (dPower a k φ f g) := by
    have hf := S.high.meas
    have hg := S.low.meas
    have hv := hφ.meas
    unfold dPower powerSlope root
    fun_prop
  have he : ∀ᵐ x, dPower a k φ f g x ∈ Icc 0 ((1+C)^a*f x) :=
    S.order.mono fun x hx => powerSlope_bound ha hk (S.low.nn x) hx ⟨hφ.nn _,hb _⟩
  have hi := S.high.int.const_mul ((1+C)^a)
  have hj := hi.mono' hm.aestronglyMeasurable (he.mono fun _ h =>
    (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨he.mono fun _ h => h.1,hj,(integral_mono_ae hj hi (he.mono fun _ h => h.2)).trans_eq ?_⟩
  exact integral_const_mul _ _

theorem dPower_limit :
    Tendsto (fun k => ∫ x, dPower a k φ f g x) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, dValue a φ f g x)) := by
  have hh : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ Ioc 0 1 := Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (1+C)^a*f x)
    (hh.mono fun k hk => (dPower_budget S ha hφ hb hk).int.aestronglyMeasurable)
    ?_ (S.high.int.const_mul _) (Eventually.of_forall fun _ => powerSlope_limit ha _ _ _)
  filter_upwards [hh] with k hk
  filter_upwards [S.order] with x hx
  have h := powerSlope_bound ha hk (S.low.nn x) hx (show φ x ∈ Icc 0 C from ⟨hφ.nn _,hb _⟩)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.dPower_budget
#print axioms StableHeat.Growth.Dyadic.dPower_limit


