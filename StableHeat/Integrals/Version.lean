import StableHeat.Integrals.Skeleton
import StableHeat.Paper.Version

/-! The rational right limit is a version of the compensated integral at each time. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Cross
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {I : ℝ → Ω → ℝ}

variable [IsProbabilityMeasure P]

lemma short_sequence (t : ℝ) :
    ∃ q : ℕ → ℝ, (∀ n, t ≤ q n) ∧ (∀ n, q n ≤ t+1) ∧ Tendsto q atTop (right t) := by
  choose u hu hu' using fun n => exists_rat_btwn (lt_add_of_pos_right t (mesh_pos n))
  refine ⟨fun n => (u n:ℝ),fun n => (hu n).le,fun n => (hu' n).le.trans ?_,?_⟩
  · apply add_le_add_right
    rw [mesh]
    exact (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · have he := (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_add t
    rw [add_zero] at he
    exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun n => (hu n).le) (fun n => (hu' n).le),
        Eventually.of_forall fun n => ⟨⟨_,rfl⟩,hu n⟩⟩

theorem HasValues.right_eq (hi : HasValues N u f I)
    (hs : ∀ᵐ w ∂P, Sides (fun t => I t w)) (ht : 0 ≤ t) :
    ∀ᵐ w ∂P, I t w = rightValue (fun r => I r w) t := by
  obtain ⟨q,hq,hb,hl⟩ := short_sequence t
  have hq' (n) := ht.trans (hq n)
  have hd (n) : LocalIntegral N 0 (q n) (source a u f t (q n))
      (fun w => I (q n) w - I t w) := by
    have he := (hi _ (hq' n)).add ((hi t ht).extend (hq n)).neg
    have heq : (fun w p => source a u f 0 (q n) w p + -source a u f 0 t w p) =
        source a u f t (q n) := by
      ext w p
      rw [← source_join _ _ _ w p ht (hq n)]
      ring
    rw [heq] at he
    exact he
  have hc := hi.shrink ht (hl.mono_right nhdsWithin_le_nhds) hb
  obtain ⟨k,hk,hv⟩ := LocalIntegral.vanish_on hd hq' MeasurableSet.univ
    (hc.mono fun _ hw _ => hw)
  filter_upwards [hs,hv] with w hw hj
  have hx := (hw.fromRight ht).comp (hl.comp hk)
  have hy := (hj (mem_univ _)).add_const (I t w)
  simp only [sub_add_cancel,zero_add] at hy
  exact tendsto_nhds_unique hy hx

theorem HasValues.regular (hi : HasValues N u f I) (h : Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) :
    IntegralProcess N u f (fun t w => rightValue (fun r => I r w) t) := by
  have hs := hi.sides h ha hf
  exact ⟨hs.mono fun _ hw => hw.cadlag,
    fun t ht => ((hi t ht).congr (hi.right_eq hs ht)).prob ht⟩

end StableHeat.Paper
