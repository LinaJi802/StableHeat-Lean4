import checks.RecordPast

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {f : Mark → ℝ}

def encode (N : Noise a P ℱ) (X Y : Path Ω) (w : Ω) : Record :=
  (recordState X w,recordState Y w,layers a (N.N w))

def marks (R : Record) := joinLayers R.2.2
def future (s : ℝ) (R : Record) := truncate (after s) R.2.2

lemma mmarks : Measurable marks := mjoin.comp measurable_snd.snd

lemma mfuture (s) : Measurable (future s) :=
  (mtruncate (after_meas _)).comp measurable_snd.snd

lemma join_future (s) (R) : joinLayers (future s R) = later s (marks R) :=
  joined (after_meas s) _

lemma recover_marks [IsProbabilityMeasure P] (N : Noise a P ℱ) (X Y) :
    marks ∘ encode N X Y =ᵐ[P] N.N :=
  (layers_ae N).mono fun _ h => layers_recover h

lemma encode_future [IsProbabilityMeasure P] (N : Noise a P ℱ) (X Y) (s) :
    future s ∘ encode N X Y =ᵐ[P] layers a ∘ later s ∘ N.N :=
  (layers_ae N).mono fun _ h => truncate_layers h (after_meas s)

lemma adapted_raw (hs : 0 ≤ s) (hf : Slab a s t f) :
    Measurable[history t] (raw marks f) := by
  have he : raw marks f = read f ∘ marks ∘ past t := by
    funext R
    change _ = read f (joinLayers (truncate (bygone t) R.2.2))
    rw [joined (mbygone t)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := bygone t)
      (μ := marks R) (f := f) (fun p hp => hf.time p fun hq => hp ⟨hs.trans_lt hq.1,hq.2⟩)).symm
  rw [he]
  exact (mread hf.meas).comp (mmarks.comp (past_read t))

def Observed (ℱ : Filtration ℝ m) (X : Path Ω) :=
  ∀ t ≥ 0, Measurable[ℱ t] (X t)

lemma Observed.all (hX : Observed ℱ X) : Measurable (recordState X) :=
  mrecordState fun r hr => (hX r hr).mono (ℱ.le _) le_rfl

lemma Observed.read (hX : Observed ℱ X) (ht : 0 ≤ t) :
    Measurable[ℱ t] (cutSheet t ∘ recordState X) := by
  let _ := ℱ t
  refine Measurable.of_eval (f := cutSheet t ∘ recordState X) ?_
  intro q
  simp only [comp_apply,cutSheet,recordState]
  split_ifs with hq
  · exact (hX _ (le_max_right _ _)).mono (ℱ.mono (max_le hq ht)) le_rfl
  exact measurable_const

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma mencode (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y) :
    Measurable (encode N X Y) :=
  hx.all.prodMk (hy.all.prodMk ((mlayers a).comp (noise_meas N)))

lemma past_encode (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y) (ht : 0 ≤ t) :
    Measurable[ℱ t] (past t ∘ encode N X Y) := by
  have hm : Measurable[ℱ t] (fun w => (N.N w).restrict (bygone t)) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.restrict_apply hB]
    exact count_adapted N ht (hB.inter (mbygone _)) fun _ hp => hp.2
  have hw := (hx.read ht).prodMk ((hy.read ht).prodMk ((mlayers a).comp hm))
  intro A hA
  let _ := N.complete
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hw hA) ?_
  filter_upwards [layers_ae N] with w hh
  simp only [mem_preimage,comp_apply,past,encode,truncate_layers hh (mbygone t)]

end StableHeat.Restart

#print axioms StableHeat.Restart.recover_marks
#print axioms StableHeat.Restart.encode_future
#print axioms StableHeat.Restart.adapted_raw
#print axioms StableHeat.Restart.mencode
#print axioms StableHeat.Restart.past_encode

