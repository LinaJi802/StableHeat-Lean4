import checks.StrengthContinuity

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

namespace Input

theorem expanded_secant (H : Input a l f) (hd : 0 < d)
    (hl : l+d ≤ 2*L) (hc : ∀ z, |f z| ≤ C) (ht : 0 < t) (x) :
    let u := fun i => insertion (θrate a l d f) K i t x
    HasSum u (diff a l d f t x) ∧ Summable (fun i => ‖u i‖) ∧
      (∑' i, |u i|) ≤ exp (∫ s in 0..t, pointPrice a L C s) * K t x := by
  have hb := point_budget H.ha (L := L) (by linarith [H.hL]) ((abs_nonneg _).trans (hc 0))
  have hv := H.secant_cost hd hl hc
  exact ⟨hv.expansion hb (H.secant_from_point hd) (H.secant_evolves hd) ht x,
    hv.absolute hb kernel_within ht x⟩

theorem duhamel_limit (H : Input a L f)
    {m e : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 < e i) (hl : ∀ i, m i + e i ≤ 2*L)
    (ht : 0 < t) (x) :
    Tendsto (fun i => diff a (m i) (e i) f t x) atTop (𝓝 (duhamelValue (rateAt a L f) t x)) := by
  have hs i : Input a (m i) f := ⟨H.ha,hn i,H.hf⟩
  obtain ⟨C,hc⟩ := H.hf.toBB.bound
  have hb := point_budget H.ha H.hL ((abs_nonneg _).trans (hc 0))
  exact series_solution_limit (U := fun i => diff a (m i) (e i) f)
    hb (fun i => (hs i).secant_cost (hp i) (hl i) hc)
    (fun _ hs => H.rate_limit hm he hn hp hs) (fun i => (hs i).secant_from_point (hp i))
    (fun i => (hs i).secant_evolves (hp i)) ht x

end Input

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.expanded_secant
#print axioms StableHeat.Mix.Input.duhamel_limit

