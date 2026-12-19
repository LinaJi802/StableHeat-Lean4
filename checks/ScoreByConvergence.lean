import checks.OrderedScoreLimit
import checks.LeftScore

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {Z : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f : ℝ → ℝ} {M : ℕ → ℝ}

theorem ordered_score (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ H : Bounds, ∀ J : ℕ, ∃ R : ℕ → ℝ,
      StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ n : ℕ, (∫⁻ v in box, Cut.diffuse v.1 μ (tailBox R n)ᶜ ∂spacetime) ≤
        ENNReal.ofReal (c * (Mix.grid J) ^ ρ a (Lambda a) * (2:ℝ)⁻¹ ^ (2*(n+1)))) ∧
      let W := restrictRule H L η J R
      IsCompact W.K ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
        Predictable (flow a) (fun t w x => rating W a d μ w t x) ∧
        Integrable (scoreFn W a d μ) ((Cloud.base a).prod (spacetime.restrict box)) ∧
        c*(Mix.grid J)^ρ a (Lambda a) ≤
          ∫ w, (∫ v in box, rating W a d μ w v.1 v.2 ∂spacetime) ∂base a := by
  filter_upwards [self_mem_nhdsWithin,
    screen_by_projection ha hμ (canonicalRun ha μ).solution hη] with L hL hs
  obtain ⟨c,hc,H,hs⟩ := hs
  refine ⟨c/8,by positivity,H,fun J => ?_⟩
  obtain ⟨R,hR,hR',hi,he⟩ := after_compact ha (show 0 < L from hL).le hc hs J
  rw [show c/4/2 = c/8 by ring] at hi
  let W := restrictRule H L η J R
  refine ⟨R,hR,hR',hi,W.compact,?_⟩
  filter_upwards [he] with d hd
  obtain ⟨hj,hj'⟩ := score_fubini W a d μ
  refine ⟨rating_predictable W a d μ,hj,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ =>
    integral_nonneg fun _ => (rating_range ..).1)).mp (hd.trans_eq hj'.symm)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.ordered_score

