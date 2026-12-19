import checks.DuhamelRemainder

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {W U : ℕ → SpaceTime}

theorem insertion_limit (h : Budget A b) (hw : ∀ i, Majorized (W i) b)
    (he : ∀ s > 0, ∀ x, Tendsto (fun i => W i s x) atTop (𝓝 (V s x)))
    (n : ℕ) (ht : 0 < t) (x) :
    Tendsto (fun i => insertion (W i) K n t x) atTop (𝓝 (insertion V K n t x)) := by
  induction n generalizing t x with
  | zero => simp only [insertion]; exact tendsto_const_nhds
  | succ n ih =>
    let F i := insertPotential (W i) (insertion (W i) K n)
    have hb i := (hw i).insert_bound ((hw i).each h kernel_within n)
    have hm s (hs : 0 < s) x : Tendsto (fun i => F i s x) atTop
        (𝓝 (insertPotential V (insertion V K n) s x)) :=
      ((he s hs x).mul (ih hs x)).neg
    exact J_tendsto Free.kernel (h.rate_n n) hb hm ht x

def duhamelValue (V : SpaceTime) (t x : ℝ) := ∑' n, insertion V K n t x

theorem series_limit (h : Budget A b) (hw : ∀ i, Majorized (W i) b)
    (he : ∀ s > 0, ∀ x, Tendsto (fun i => W i s x) atTop (𝓝 (V s x)))
    (ht : 0 < t) (x) :
    Tendsto (fun i => duhamelValue (W i) t x) atTop (𝓝 (duhamelValue V t x)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun i n => insertion (W i) K n t x)
    (g := fun n => insertion V K n t x) (portion_sum A t x).summable
      (fun n => insertion_limit h hw he n ht x) ?_
  filter_upwards with i n
  rw [Real.norm_eq_abs]
  exact ((hw i).each h kernel_within n).bound t ht x

theorem series_solution_limit (h : Budget A b) (hw : ∀ i, Majorized (W i) b)
    (he : ∀ s > 0, ∀ x, Tendsto (fun i => W i s x) atTop (𝓝 (V s x)))
    (hu : ∀ i, Within K (U i)) (ha : ∀ i, Evolves K (insertPotential (W i) (U i)) (U i))
    (ht : 0 < t) (x) :
    Tendsto (fun i => U i t x) atTop (𝓝 (duhamelValue V t x)) :=
  (series_limit h hw he ht x).congr (fun i => ((hw i).expansion h (hu i) (ha i) ht x).tsum_eq)

end StableHeat.Mix

#print axioms StableHeat.Mix.insertion_limit
#print axioms StableHeat.Mix.series_limit
#print axioms StableHeat.Mix.series_solution_limit

