import StableHeat.Picard.Good

/-! The strictly earlier configuration is a predictable process. This also keeps exceptional configurations out of the definition of predictability. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open MeasurableSpace

def pastSet (t : ℝ) := {p : Mark | p.1 < t}
lemma pastSet_meas (t) : MeasurableSet (pastSet t) := measurable_fst measurableSet_Iio
lemma pastSet_mono : Monotone pastSet := fun _ _ h _ hp => lt_of_lt_of_le hp h

def history (t : ℝ) (ω : World) : World :=
  fun n => ⟨(ω n : Measure Mark).restrict (pastSet t),inferInstance⟩

lemma history_N (t ω) : N (history t ω) = (N ω).restrict (pastSet t) :=
  (Measure.restrict_sum _ (pastSet_meas t)).symm

lemma past_count (a t) (n : ℕ) {A : Set Mark} (hA : MeasurableSet A) :
    Measurable[flow a t] (fun ω : World => (ω n : Measure Mark) (A ∩ pastSet t)) := by
  have hm := hA.inter (pastSet_meas t)
  apply past_map ((Measure.measurable_coe hm).comp (measurable_subtypeVal.comp
    (measurable_pi_apply n)))
  intro ω p hp
  let j := spanningSetsIndex (intensity a) p
  change (Function.update ω j (put (ω j) p) n : Measure Mark) _ = (ω n : Measure Mark) (A ∩ pastSet t)
  by_cases h : n = j
  · rw [h,Function.update_self]
    change ((ω j : Measure Mark) + Measure.dirac p) _ = _
    rw [add_apply,Measure.dirac_apply' _ hm,indicator_of_notMem (show p ∉ A ∩ pastSet t from fun h => hp.not_ge
      (le_of_lt h.2)),add_zero]
  rw [Function.update_of_ne h]

lemma history_count (t : ℝ) (m : Measure Mark) (A : Set Mark) (c : ℝ≥0∞) :
    c < m (A ∩ pastSet t) ↔ ∃ q : ℚ, (q:ℝ) < t ∧ c < m (A ∩ pastSet q) := by
  let I := {q : ℚ // (q:ℝ) < t}
  let f : I → Set Mark := fun q => A ∩ pastSet q.1
  have hd : Directed (· ⊆ ·) f := by
    intro i j
    rcases le_total i.1 j.1 with h|h
    · exact ⟨j,inter_subset_inter_right _ (pastSet_mono (by exact_mod_cast h)),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,inter_subset_inter_right _ (pastSet_mono (by exact_mod_cast h))⟩
  have hu : A ∩ pastSet t = ⋃ q, f q := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨q,hq,ht⟩ := exists_rat_btwn (show p.1 < t from hp.2)
      exact ⟨⟨q,ht⟩,hp.1,hq⟩
    · rintro ⟨q,hq⟩
      exact ⟨hq.1,pastSet_mono q.2.le hq.2⟩
  rw [hu,← setLIntegral_one,setLIntegral_iUnion_of_directed _ hd,lt_iSup_iff]
  simp only [setLIntegral_one,I,Subtype.exists,f, exists_prop]

lemma history_pred (a) : Measurable[pred (flow a)]
    (fun w : ℝ × World => history w.1 w.2) := by
  let _ : MeasurableSpace (ℝ × World) := pred (flow a)
  refine Measurable.of_eval fun n => Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun A hA => measurable_of_Ioi fun c => ?_)
  have he : (fun w : ℝ × World => ((w.2 n : Measure Mark).restrict (pastSet w.1)) A) ⁻¹'
      Ioi c = ⋃ q : ℚ, Ioi (q:ℝ) ×ˢ {ω : World | c < (ω n : Measure Mark) (A ∩ pastSet q)} := by
    ext w
    simp only [mem_preimage,mem_Ioi,Measure.restrict_apply hA,mem_iUnion,
      mem_prod,mem_ofPred_eq]
    exact history_count _ _ _ _
  rw [he]
  exact MeasurableSet.iUnion fun q => measurableSet_generateFrom
    ⟨q,_,past_count a q n hA measurableSet_Ioi,rfl⟩

lemma pred_time {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ m) :
    Measurable[pred ℱ] (Prod.fst : ℝ × Ω → ℝ) :=
  measurable_of_Ioi fun r => measurableSet_generateFrom ⟨r,univ,MeasurableSet.univ,by ext; simp⟩

end StableHeat.Cut
