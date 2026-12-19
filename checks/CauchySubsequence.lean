import checks.AreaFatou

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {L : ℕ → Ω → ℝ}

def probCauchy (P₀ : Measure Ω) (L : ℕ → Ω → ℝ) :=
  ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    P₀.real {o | ε < |L m o - L n o|} < η

lemma summable_grid : Summable grid :=
  summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

omit [IsProbabilityMeasure P₀] in
lemma step_control (he : probCauchy P₀ L) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ n, P₀.real {o | grid n < |L (φ n) o - L (φ (n+1)) o|} < grid n := by
  choose N hN using fun n => he (grid n) (grid_pos n) (grid n) (grid_pos n)
  let φ := fun n => max n (max (N n) (N (n-1)))
  refine ⟨φ,tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_id,fun n => ?_⟩
  exact hN n _ ((le_max_left ..).trans (le_max_right ..)) _
    ((le_max_right ..).trans (le_max_right ..))

lemma prob_cauchy_ae (he : probCauchy P₀ L) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ o ∂P₀, CauchySeq (fun n => L (φ n) o) := by
  obtain ⟨φ,ht,hφ⟩ := step_control he
  let E := fun n => {o | grid n < |L (φ n) o - L (φ (n+1)) o|}
  have hb : (∑' n, P₀ (E n)) ≠ ∞ := by
    have hl (n) : P₀ (E n) ≤ ENNReal.ofReal (grid n) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hφ n).le)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hl)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (grid_pos n).le) summable_grid]
    exact ENNReal.ofReal_ne_top
  refine ⟨φ,ht,?_⟩
  filter_upwards [ae_eventually_notMem (s := E) hb] with o ho
  refine cauchySeq_of_summable_dist (summable_grid.of_norm_bounded_eventually_nat ?_)
  filter_upwards [ho] with n hn
  rw [Real.norm_of_nonneg dist_nonneg,Real.dist_eq]
  exact le_of_not_gt hn

theorem cauchy_subsequence (he : probCauchy P₀ L) (hm : ∀ n, Measurable (L n)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∃ Z, TendstoInMeasure P₀ (fun n => L (φ n)) atTop Z := by
  obtain ⟨φ,ht,hφ⟩ := prob_cauchy_ae he
  refine ⟨φ,ht,fun o => limUnder atTop (fun n => L (φ n) o),
    tendstoInMeasure_of_tendsto_ae (fun _ => (hm _).aestronglyMeasurable) ?_⟩
  filter_upwards [hφ] with o ho
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ho)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.summable_grid
#print axioms StableHeat.Cut.Ranked.step_control
#print axioms StableHeat.Cut.Ranked.prob_cauchy_ae
#print axioms StableHeat.Cut.Ranked.cauchy_subsequence

