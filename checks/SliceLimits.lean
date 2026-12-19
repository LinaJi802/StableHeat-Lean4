import checks.SliceDiscrepancy

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l u m : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}

abbrev sliceAt (X : Lone T) (t : ℝ) := fun y => X (t,y)

lemma spatial_limit (hi : ∀ n, Integrable (sliceAt (V n) t)) (hx : Integrable (sliceAt X t))
    (he : Tendsto (fun n => sliceError (V n) X t) atTop (𝓝 0))
    (hm : Measurable φ) (hb : ∀ y, |φ y| ≤ c) :
    Tendsto (fun n => pairPoint φ (V n) t) atTop (𝓝 (pairPoint φ X t)) := by
  have hw (Y : Lone T) (hY : Integrable (sliceAt Y t)) :
      Integrable (fun y => Y (t,y)*φ y) :=
    hY.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hb y))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => sliceError (V n) X t * c) _ (𝓝 0) by
      simpa using he.mul_const c) (fun _ => dist_nonneg) (fun n => ?_)
  rw [Real.dist_eq,pairPoint,pairPoint,← integral_sub (hw _ (hi n)) (hw _ hx),sliceError,
    ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hw _ (hi n)).sub (hw _ hx)).abs (((hi n).sub hx).abs.mul_const c) ?_)
  intro y
  dsimp [sliceAt]
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

def sliceGood (V : ℕ → Lone T) (X : Lone T) (t : ℝ) :=
  (∀ n, Integrable (sliceAt (V n) t)) ∧ Integrable (sliceAt X t) ∧
    Tendsto (fun n => sliceError (V n) X t) atTop (𝓝 0)

theorem field_subseq (h : Tendsto V atTop (𝓝 X)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ v ∂strip T,
      Tendsto (fun n => V (k n) v) atTop (𝓝 (X v)) ∧ sliceGood (V ∘ k) X v.1 := by
  obtain ⟨i,hi,hu⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  obtain ⟨j,hj,hv⟩ := ((slice_in_measure h).comp hi.tendsto_atTop).exists_seq_tendsto_ae
  let k := i ∘ j
  have hf : ∀ᵐ t ∂spanTime T, sliceGood (V ∘ k) X t :=
    (ae_all_iff.mpr (fun n => (L1.integrable_coeFn (V (k n))).prod_right_ae)).and
      ((L1.integrable_coeFn X).prod_right_ae.and hv)
  refine ⟨k,hi.comp hj,?_⟩
  filter_upwards [hu,Measure.quasiMeasurePreserving_fst.ae hf] with v h₁ h₂
  exact ⟨h₁.comp hj.tendsto_atTop,h₂⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.spatial_limit
#print axioms StableHeat.Selection.Randomized.field_subseq

