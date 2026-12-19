import StableHeat.Strong.Closure

/-! Transfer of sequentially continuous observables using compact containment and countable probes. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}




def CompactAlong (Y : ℕ → State) : Prop := ∃ K : Set State, IsCompact K ∧ ∀ᶠ n in L, Y n ∈ K

lemma Run.packed (R : Run a μ d) (ht : 0 ≤ t) :
    ∀ᵐ w ∂dist a, CompactAlong (fun n => Cut.state a (d n) μ t (w.get n)) := by
  let Y := fun n => Cut.state a (d n) μ t
  have hm (n) : Measurable (Y n) := (Cut.adapted _ _ _ _).mono ((flow a).le t) le_rfl
  have hh (n : ℕ) := Loeb.tight (ν := Cut.diffuse t μ) (P := base a) hm
    (fun n _ hA => (mass_lintegral R.ha (R.hd n) μ ht hA).le) (weightAt_pos n)
  choose K hc hk hp using hh
  let D := fun k => ev fun n => Y n ⁻¹' K k
  have hu : ∀ᵐ w ∂dist a, w ∈ ⋃ k, D k := by
    apply ae_iff.mpr
    change dist a (⋃ k, D k)ᶜ = 0
    have hl := ENNReal.tendsto_coe.mpr weightAt_zero
    rw [ENNReal.coe_zero] at hl
    have hv := hl.add hl
    rw [zero_add] at hv
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hv fun k => ?_)
    refine (measure_mono (compl_subset_compl.mpr (subset_iUnion D k))).trans ?_
    have he := event (base a) (fun n => (hm n (hk k)).compl)
    rw [ev_compl] at he
    exact le_of_tendsto' he (hp k)
  filter_upwards [hu] with w hw
  obtain ⟨k,hk⟩ := mem_iUnion.mp hw
  exact ⟨K k,hc k,hk⟩

def coordinates (ν : State) (n : ℕ) (q : ℚ) := M (mesh n) q ν
lemma continuous_coordinates : Continuous coordinates :=
  continuous_pi fun _ => continuous_pi fun _ => M_cont (mesh_pos _) _

lemma seq_transfer {Y : ℕ → State} (hc : CompactAlong Y) (hy : Tendsto Y L (𝓝 μ))
    {E : Type*} [TopologicalSpace E] {f : State → E}
    (hs : ∀ Z : ℕ → State, Tendsto Z atTop (𝓝 μ) → Tendsto (f ∘ Z) atTop (𝓝 (f μ))) :
    Tendsto (f ∘ Y) L (𝓝 (f μ)) := by
  obtain ⟨K,hK,hk⟩ := hc
  by_contra h
  obtain ⟨A,hA,ha⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  let D := {ν ∈ K | f ν ∉ A}
  have hd : coordinates μ ∈ closure (coordinates '' D) := by
    apply mem_closure_iff_frequently.mpr
    intro hn
    have hu := ((continuous_coordinates.tendsto μ).comp hy).eventually hn
    obtain ⟨i,hi,hi',hi''⟩ := (ha.and_eventually (hk.and hu)).exists
    exact hi'' ⟨Y i,⟨hi',hi⟩,rfl⟩
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hd
  choose Z hZ he using hz
  rw [show z = coordinates ∘ Z from (funext he).symm] at ht
  have hlim : Tendsto Z atTop (𝓝 μ) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n => (hZ n).1)
      fun ν _ hn => ?_
    have h' := hn.tendsto_comp (continuous_coordinates.tendsto ν)
    obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp h'
    have he := tendsto_nhds_unique hu (ht.mono_left hU)
    exact identify fun n q => congrFun (congrFun he n) q
  obtain ⟨i,hi⟩ := (hs Z hlim).eventually (eventually_mem_set.mpr hA) |>.exists
  exact (hZ i).2 hi

end StableHeat.Joint
