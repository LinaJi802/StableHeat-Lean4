import StableHeat.Loeb.Internal

/-! Countable saturation by diagonalization. Finite satisfiability on the ultrafilter gives one sample satisfying all the constraints. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω E : Type*}
lemma diagonal [Nonempty Ω] (A : ℕ → ℕ → Set Ω) (x : ℕ → Sample Ω)
    (h : ∀ k, ∀ i ≤ k, x k ∈ ev (A i)) :
    ∃ z, ∀ i, z ∈ ev (A i) := by
  let R := fun n k => ∀ i ≤ k, (x k).get n ∈ A i n
  have he (k) : ∀ᶠ n in L, R n k := by
    exact (eventually_all_finite (finite_Iic k)).mpr fun i hi => h k i hi
  have hs (n m : ℕ) : ∃ z : Ω, ∀ k < m, R n k → z ∈ A k n := by
    induction m with
    | zero => exact ⟨Classical.arbitrary Ω,by simp⟩
    | succ m ih =>
      by_cases hm : R n m
      · exact ⟨(x m).get n,fun k hk _ => hm k (Nat.le_of_lt_succ hk)⟩
      obtain ⟨z,hz⟩ := ih
      refine ⟨z,fun k hk hr => hz k ?_ hr⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hk) (fun h => hm (h ▸ hr))
  choose z hz using fun n => hs n n
  refine ⟨⟨z⟩,fun i => ?_⟩
  exact ((he i).and ((eventually_gt_atTop i).filter_mono finer)).mono
    fun n hn => hz n i hn.2 hn.1

lemma saturation [MeasurableSpace Ω] [Nonempty Ω] {s : ℕ → Set (Sample Ω)}
    (hs : ∀ n, s n ∈ ringSets (inferInstance : MeasurableSpace Ω))
    (hm : Antitone s) (he : (⋂ n, s n) = ∅) : ∃ n, s n = ∅ := by
  by_contra! h
  choose x hx using h
  choose A _ hA using hs
  obtain ⟨z,hz⟩ := diagonal A x (fun k i hi => by rw [hA]; exact hm hi (hx k))
  have hh : z ∈ ⋂ n, s n := mem_iInter.mpr fun n => by rw [← hA]; exact hz n
  rw [he] at hh; exact hh

lemma compact_limit [TopologicalSpace E] {K : Set E} (hk : IsCompact K) {f : ℕ → E}
    (hf : ∀ᶠ n in L, f n ∈ K) :
    ∃ x ∈ K, Tendsto f L (𝓝 x) :=
  hk.ultrafilter_le_nhds (U.map f) (le_principal_iff.mpr hf)

lemma ulim [Nonempty E] [TopologicalSpace E] [CompactSpace E] (f : ℕ → E) :
    Tendsto f L (𝓝 (L.limUnder f)) :=
  tendsto_nhds_limUnder ⟨_,(U.map f).le_nhds_lim⟩

end StableHeat.Loeb
