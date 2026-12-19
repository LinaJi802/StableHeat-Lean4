import checks.CoefficientExhaustion

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

/-- A single subsequence for a countable family of convergences in
probability.  The index will include the side, the test and the time. -/
lemma one_subsequence {I : Type*} [Countable I] [Nonempty I]
    {A : I → ℕ → Ω → ℝ} {B : I → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure P (A i) atTop (B i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ w ∂P, ∀ i, Tendsto (fun n => A i (k n) w) atTop (𝓝 (B i w)) := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  let E := fun i n j => {w | mesh n ≤ dist (A (e i) j w) (B (e i) w)}
  have hv (n) : ∀ᶠ j in atTop, n ≤ j ∧ ∀ i ∈ Finset.range (n+1), P (E i n j) < dime n := by
    refine (eventually_ge_atTop n).and ((eventually_all_finite (Finset.range (n+1)).finite_toSet).mpr fun i _ => ?_)
    exact (tendstoInMeasure_iff_dist.mp (h (e i)) _ (mesh_pos n)).eventually
      (gt_mem_nhds (dime_pos n))
  choose u hu using fun n => (hv n).exists
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => (hu n).1) tendsto_id
  obtain ⟨r,hr,hr'⟩ := strictMono_subseq_of_tendsto_atTop ht
  refine ⟨u ∘ r,hr',ae_all_iff.mpr ?_⟩
  intro i
  obtain ⟨l,rfl⟩ := he i
  let D := fun n => if l ≤ n then E l n (u n) else ∅
  have hb : (∑' n, P (D n)) < ∞ := by
    apply lt_of_le_of_lt _ (ENNReal.tsum_geometric_two.trans_lt (by norm_num))
    refine tsum_le_tsum (fun n => ?_)
    dsimp [D]
    split
    · rename_i h
      exact ((hu n).2 l (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).le
    simp
  filter_upwards [ae_eventually_notMem (s := D) hb.ne] with w hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (mesh_limit.mono_right nhdsWithin_le_nhds |>.comp hr.tendsto_atTop)
      (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hr.tendsto_atTop.eventually hw,hr.tendsto_atTop.eventually
    (eventually_ge_atTop l)] with n hn hl
  rw [show D (r n) = E l (r n) (u (r n)) from ite_eq_left hl] at hn
  exact (lt_of_not_ge hn).le

end StableHeat.Restart

#print axioms StableHeat.Restart.one_subsequence

