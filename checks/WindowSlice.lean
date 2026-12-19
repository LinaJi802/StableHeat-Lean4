import checks.WindowTests

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Reading measure-valued observations in the density formulas for
almost every τ. No density is selected at a random jump time. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {B K : ℝ}
local notation "Y₀" => yValue Y a h d b₀
local notation "L₀" => lValue X Y a h C b₀
local notation "J₀" => jValue X Y u u' a h b₀
local notation "Y₁" => ySpeed X Y u u' a h d b₀
local notation "L₁" => lSpeed X Y u u' a h C b₀


lemma ratio_eq (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hc : 0 ≤ C) (D x) :
    spread (zoom a r x (carrier a (spatial a C))) f g / D =
      ratio a D r x f g (spatial a C) := by
  rw [ratio,PiD,← (excess_int S (zoom_data (carrier_data ha hc) hr a x)).2]
  refine congrArg (· / D) (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only [excess,zoom,carrier,infiniteTest,coord]
  ring

lemma Live.remaining_pos (L : Live X Y u u' a z h b₀)
    (hw : Wide a h) (ht : t ∈ Icc 0 (spanTime h b₀.1.1)) :
    0 < remaining h b₀ t := by
  unfold remaining oldTime
  linarith only [hw.step.1,(hw.actual L.inRect.1 ht).1.2]

lemma Live.y_nn (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hd : 0 ≤ d)
    (ht : t ∈ Icc 0 (spanTime h b₀.1.1)) : 0 ≤ Y₀ t :=
  integral_nonneg (zoom_data (guard_data hw.alpha hd) (L.remaining_pos hw ht) a b₀.1.2).nn

lemma Live.observations (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hc : 0 ≤ C) (d : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 (spanTime h b₀.1.1) →
      let s := oldTime h b₀ t
      let r := remaining h b₀ t
      let D := testGap X Y a h b₀ t
      let f := u s b₀.2
      let g := u' s b₀.2
      Scene f g ∧ D = spread (infiniteTest a r b₀.1.2) f g ∧
        yValue Y a h d b₀ t = bar a r b₀.1.2 g (guardTest a d) ∧
        L₀ t = log (ratio a D r b₀.1.2 f g (spatial a C)) := by
  filter_upwards [L.onPath.zoom hw L.inRect.1,ae_reclock hw L.inRect.1 L.onPath.2]
    with t ht hτ he
  obtain ⟨S,hS⟩ := ht he
  refine ⟨S,hS _,(hτ he).2.eval _,congrArg Real.log ?_⟩
  rw [piValue]
  dsimp only
  rw [hS]
  exact ratio_eq S hw.alpha (L.remaining_pos hw he) hc _ _

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ratio_eq
#print axioms StableHeat.Growth.Sampling.Live.remaining_pos
#print axioms StableHeat.Growth.Sampling.Live.y_nn
#print axioms StableHeat.Growth.Sampling.Live.observations

