import checks.InnerClock
import checks.DenominatorTilt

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

variable {K : Ω × Mark → ℝ≥0∞}

lemma before_clock (hh : 0 < h) (ht : 0 ≤ t)
    (H : Balance N Q (age h t u) (laplaceRate a f ξ')) (hK : MarkTest ℱ K) :
    (∫⁻ w, ∫⁻ p in markSpan 0 (age h t u), K (w,p) ∂N.N w ∂Q) =
      ∫⁻ w, ∫⁻ v in Ioc (0:ℝ) u, ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, ENNReal.ofReal (exp (-shock a f ξ' (w,age h t v,b))) *
          K (w,age h t v,b) ∂marks a ∂volume ∂Q := by
  have he := H.on_clock (clock_gap hh ht u) hK
  obtain ⟨hx,hy,hz⟩ := inside_time hh ht u
  rw [hx,hz,hy] at he
  exact he

theorem moving_martingale_clock [IsProbabilityMeasure P]
    {b δ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ)
    (hh : 0 < h) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H : Segment N η Y ξ' (age h t u)) (x : ℝ) :
    let V := cone a (t+h) x
    let W := stream a (t+h) (age h t u) x b δ
    let R := tiltBy P (currentExp Y V) (age h t u)
    IsProbabilityMeasure R ∧
    Martingale (fun i : Icc (0:ℝ) u => relativeNow Y V W (age h t i.val))
      (innerClock ℱ hh ht u) R ∧
    ∀ K, MarkTest ℱ K →
      (∫⁻ w, ∫⁻ p in markSpan 0 (age h t u), K (w,p) ∂N.N w ∂R) =
      ∫⁻ w, ∫⁻ v in Ioc (0:ℝ) u, ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, ENNReal.ofReal (exp (-shock a V ξ' (w,age h t v,b))) *
          K (w,age h t v,b) ∂marks a ∂volume ∂R := by
  have h₀ : 0 ≤ age h t u := by
    simpa only [(span_endpoints hh ht).2.1] using (age_monotone hh ht).monotone hu
  obtain ⟨hp,hm,he⟩ := moving_martingale ha hb hd h₀
    (sub_pos.mp (clock_gap hh ht u)) H x
  exact ⟨hp,inside_clock hh ht u he,fun _ hK => before_clock hh ht hm hK⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.before_clock
#print axioms StableHeat.Growth.Sampling.Quadratic.moving_martingale_clock

