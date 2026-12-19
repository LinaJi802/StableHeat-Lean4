import checks.MassExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! First mass crossing on the original time axis and its image in the
moving clock. This includes the convention of stopping at the horizon. -/

def exitSet (t c : ℝ) (M : ℝ → ℝ) := {s | s = t ∨ 0 ≤ s ∧ c < M s}
def firstMass (t c : ℝ) (M : ℝ → ℝ) := sInf (exitSet t c M)
def readTime (h t s : ℝ) := log ((t+h)/(t+h-s))
def massClock (h t c : ℝ) (M : ℝ → ℝ) := readTime h t (firstMass t c M)
variable {M : ℝ → ℝ}

lemma mass_nonneg (ht : 0 ≤ t) : 0 ≤ firstMass t c M := by
  refine le_csInf ⟨t,Or.inl rfl⟩ ?_
  rintro s (hs|hs)
  · exact ht.trans_eq hs.symm
  exact hs.1

lemma mass_le_hit (ht : 0 ≤ t) (he : s ∈ exitSet t c M) :
    firstMass t c M ≤ s := by
  refine csInf_le ⟨0,?_⟩ he
  rintro r (hr|hr)
  · exact ht.trans_eq hr.symm
  exact hr.1

lemma mass_before (he : firstMass t c M < t) :
    ∃ s ∈ Ico (0:ℝ) t, c < M s := by
  have hn : (exitSet t c M).Nonempty := ⟨t,Or.inl rfl⟩
  obtain ⟨s,h,hs⟩ := exists_lt_of_csInf_lt hn he
  have hv := h.resolve_left hs.ne
  exact ⟨s,⟨hv.1,hs⟩,hv.2⟩

lemma time_mono (hh : 0 < h) (ht : 0 ≤ t) (he : s ≤ r) (hr : r ≤ t) :
    readTime h t s ≤ readTime h t r := by
  have hi : 0 < t+h-r := by linarith
  have hj : 0 < t+h-s := by linarith
  exact log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
    hi (sub_le_sub_left he _))

lemma clock_range (hh : 0 < h) (ht : 0 ≤ t) :
    massClock h t c M ∈ Icc 0 (spanTime h t) := by
  have he : firstMass t c M ≤ t := mass_le_hit ht (Or.inl rfl)
  have hu : readTime h t 0 = 0 := by
    rw [readTime,sub_zero,div_self (by positivity : t+h ≠ 0),log_one]
  have hv : readTime h t t = spanTime h t := by rw [readTime,add_sub_cancel_left,spanTime]
  exact ⟨hu.symm.trans_le (time_mono hh ht (mass_nonneg ht) he),
    (time_mono hh ht he le_rfl).trans_eq hv⟩

lemma clock_before (he : massClock h t c M < spanTime h t) (ht : 0 ≤ t) :
    ∃ s ∈ Ico (0:ℝ) t, c < M s := by
  apply mass_before
  refine lt_of_le_of_ne (mass_le_hit ht (Or.inl rfl)) (fun hv => ?_)
  rw [massClock,hv,readTime,add_sub_cancel_left] at he
  exact (lt_irrefl _ he)

lemma Wide.under (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1)
    (hs : s ∈ Ico 0 (massClock h t c M)) :
    M (age h t s) ≤ c := by
  have hn : 0 ≤ t := by linarith [ht.1]
  have hx := hw.actual ht (show s ∈ Icc 0 (spanTime h t) from
    ⟨hs.1,hs.2.le.trans (clock_range hw.step.1 hn).2⟩)
  by_contra! hu
  have he := mass_le_hit (M := M) (c := c) hn (Or.inr ⟨hx.1.1,hu⟩)
  have ht' : 0 < t+h := add_pos_of_nonneg_of_pos hn hw.step.1
  have hr : 0 < t+h-age h t s := by linarith [hx.1.2,hw.step.1]
  refine hs.2.not_ge ((time_mono hw.step.1 hn he hx.1.2).trans_eq ?_)
  rw [readTime,log_div ht'.ne' hr.ne',hx.2,sub_sub_cancel]

lemma clock_fee (ht : t ∈ Icc (1/2:ℝ) 1) (hh : h ∈ Ioo (0:ℝ) (1/4))
    (hs : s ∈ Ico 0 t) (hv : c < M s) :
    exp (massClock h t c M / 4) ≤ fee s t := by
  have ht' := hs.1.trans hs.2.le
  have hhit := mass_le_hit (M := M) (c := c) ht' (Or.inr ⟨hs.1,hv⟩)
  refine (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (time_mono hh.1 ht' hhit hs.2.le) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  have hr := sub_pos.mpr hs.2
  have ha : 0 < t+h := by linarith [hh.1]
  have hb : 0 < t+h-s := by linarith [hh.1]
  have hl : log (t+h) ≤ 1 := (log_le_sub_one_of_pos ha).trans (by linarith [ht.2,hh.2])
  have hl' : log (t-s) ≤ log (t+h-s) := log_le_log hr (by linarith [hh.1])
  have h₂ : 1/2 ≤ log 2 := by
    have h₃ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h₃
    linarith only [h₃]
  rw [fee,ite_eq_left hs.2,← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (by norm_num) (by positivity),log_rpow hr,readTime,log_div ha.ne' hb.ne']
  linarith only [hl,hl',h₂]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.clock_range
#print axioms StableHeat.Growth.Sampling.clock_before
#print axioms StableHeat.Growth.Sampling.Wide.under
#print axioms StableHeat.Growth.Sampling.clock_fee

