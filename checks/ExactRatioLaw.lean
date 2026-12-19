import checks.RelativeClockValue

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

theorem denominator_law [IsProbabilityMeasure P]
    {b δ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hd : 0 < δ)
    (hh : 0 < h) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H : Segment N η Y ξ' (age h t u)) (x : ℝ) :
    let V := cone a (t+h) x
    let R := tiltBy P (currentExp Y V) (age h t u)
    IsProbabilityMeasure R ∧
    Martingale (fun i : Icc (0:ℝ) u => clockQuotient Y a b δ h t u x i.val)
      (innerClock ℱ hh ht u) R ∧
    ∀ K, MarkTest ℱ K →
      (∫⁻ w, ∫⁻ p in markSpan 0 (age h t u), K (w,p) ∂N.N w ∂R) =
      ∫⁻ w, ∫⁻ v in Ioc (0:ℝ) u, ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, ENNReal.ofReal (exp (-shock a V ξ' (w,age h t v,b))) *
          K (w,age h t v,b) ∂marks a ∂volume ∂R := by
  obtain ⟨hp,hm,hc⟩ := moving_martingale_clock ha hb.le hd hh ht hu H x
  refine ⟨hp,?_,hc⟩
  have he : (fun i : Icc (0:ℝ) u => clockQuotient Y a b δ h t u x i.val) =
      fun i => relativeNow Y (cone a (t+h) x) (stream a (t+h) (age h t u) x b δ)
        (age h t i.val) :=
    funext fun i => clockQuotient_eq ha hb hd hh ht i.property.2 Y x
  rw [he]
  exact hm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.denominator_law

