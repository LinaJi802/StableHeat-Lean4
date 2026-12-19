import StableHeat.Forecast.Identify

/-! Joint and past measurability of right-continuous finite-measure-valued paths. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}


namespace Round
def q (n : ℕ) : ℝ := ((exists_surjective_nat ℚ).choose n : ℝ)
lemma exists_q (j : ℕ) (t : ℝ) : ∃ n, t < q n ∧ q n < t+mesh j := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right t (mesh_pos j))
  obtain ⟨n,hn⟩ := (exists_surjective_nat ℚ).choose_spec r
  exact ⟨n,by simpa only [q,hn] using And.intro hr hr'⟩

def idx (j : ℕ) (t : ℝ) := Nat.find (exists_q j t)
def nextTime (j : ℕ) (t : ℝ) := q (idx j t)
lemma midx (j) : Measurable (idx j) :=
  measurable_find (exists_q j) fun i => (measurableSet_Iio (a := q i)).inter
    (measurableSet_lt (measurable_const (a := q i)) (measurable_id'.add (measurable_const (a := mesh j))))
lemma spec (j t) : t < nextTime j t ∧ nextTime j t < t+mesh j := Nat.find_spec (exists_q j t)
lemma limit (t) : Tendsto (fun j => nextTime j t) atTop (𝓝[>] t) := by
  have hu := (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_add t
  rw [add_zero] at hu
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => (spec j t).1.le) (fun j => (spec j t).2.le),Eventually.of_forall fun j => (spec j t).1⟩

lemma sample {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {Y : ℕ → S → E} {I : S → ℕ} (hi : Measurable I) (hy : ∀ n, Measurable (Y n)) :
    Measurable (fun s => Y (I s) s) := by
  intro A hA
  rw [show (fun s => Y (I s) s) ⁻¹' A = ⋃ n, (I ⁻¹' {n}) ∩ (Y n ⁻¹' A) by ext; simp]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton _)).inter (hy n hA)

end Round

lemma joint_right (hm : ∀ t, Measurable (X t)) (hc : ∀ w, IsRightContinuous (fun t => X t w)) :
    Measurable (fun z : Ω × ℝ => X z.2 z.1) := by
  apply measure_meas
  intro f
  have hh (j) : Measurable (fun z : Ω × ℝ => readTest f (X (Round.nextTime j z.2) z.1)) :=
    Round.sample (Y := fun n z => readTest f (X (Round.q n) z.1))
      ((Round.midx j).comp measurable_snd) (fun n => (meval f).comp ((hm (Round.q n)).comp (f := fun z : Ω × ℝ => z.1) measurable_fst))
  exact measurable_of_tendsto_metrizable hh (tendsto_pi_nhds.mpr fun z =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (((hc z.1) z.2).tendsto.comp (Round.limit z.2)) f)

lemma joint_past (hm : ∀ t ≥ 0, Measurable[ℱ t] (X t))
    (hc : ∀ w, IsCadlag (fun t => X (max t 0) w)) (ht : 0 ≤ t) :
    @Measurable (Ω × ℝ) State ((ℱ t).prod inferInstance) _
      (fun z => X (max (min z.2 t) 0) z.1) := by
  let _ := ℱ t
  refine joint_right (X := fun r => X (max (min r t) 0)) (fun r => ?_) fun w r => ?_
  · exact (hm _ (le_max_right _ _)).mono (ℱ.mono (max_le (min_le_right _ _) ht)) le_rfl
  · by_cases h : r < t
    · change Tendsto _ _ (𝓝 (X (max (min r t) 0) w))
      rw [min_eq_left h.le]
      refine ((hc w).isRightContinuous r).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
      simp [min_eq_left (le_of_lt hs)]
    · have h' := le_of_not_gt h
      change Tendsto _ _ (𝓝 (X (max (min r t) 0) w))
      rw [min_eq_right h']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [min_eq_right (h'.trans (le_of_lt hs))]

end StableHeat.Joint
