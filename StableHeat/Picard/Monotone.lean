import StableHeat.Picard.Field

/-! Causality, comparison in the initial state and in one mark, and
passage through the monotone limit. All identities here are pathwise. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE SPDE.Dynkin Levy Cloud
open scoped ENNReal
variable {a d : ℝ} {μ ν : State} {V W : Values}

lemma mark_action (a d μ V ω t x p) :
    action a d μ V (mark a ω p) t x =
      seed a d μ t x + ((∫⁻ q, carry a d t x q * pay a d V (mark a ω p) q ∂N ω) +
        carry a d t x p * pay a d V (mark a ω p) p) := by
  rw [action,mark,add_N,lintegral_add_measure,lintegral_dirac]

lemma action_before (d μ) (hv : Before a V) : Before a (action a d μ V) := by
  intro ω t x p hp
  have he : carry a d t x p = 0 := ite_eq_right fun h => h.2.not_ge hp
  rw [mark_action,he,zero_mul,add_zero,action]
  congr 1
  apply lintegral_congr
  intro q
  by_cases ht : q.1 < t
  · rw [pay,pay,hv _ _ _ p (ht.le.trans hp)]
  · rw [show carry a d t x q = 0 from ite_eq_right (fun h => ht h.2),zero_mul,zero_mul]

lemma iter_before (a d μ n) : Before a (iterate a d μ n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ n ih => exact action_before d μ ih

lemma limit_before (a d μ) : Before a (limit a d μ) := by
  intro ω t x p hp
  exact iSup_congr fun n => iter_before a d μ n ω t x p hp

lemma bill_insert (a d μ ω p) : bill a d μ (mark a ω p) p = bill a d μ ω p := by
  rw [bill,pay,limit_before _ _ _ _ _ _ p le_rfl]
  rfl

lemma heat_mono (h : (μ : Measure ℝ) ≤ ν) (t x) : heat μ t x ≤ heat ν t x := by
  by_cases ht : 0 < t
  · refine ENNReal.ofReal_le_ofReal (integral_mono_measure h
      (ae_of_all _ fun y => (Jump.heat_pos ht x y).le) ?_)
    obtain ⟨C,hC⟩ := (heatTest_data ht x).bound
    exact Integrable.of_bound (heatTest_data ht x).meas.aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)
  have he (μ : State) : M t x μ = 0 := by
    simp [M,eval,heatTest,Heat.K,sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
  simp [heat,he]

lemma seed_mono (h : (μ : Measure ℝ) ≤ ν) (a d t x) : seed a d μ t x ≤ seed a d ν t x := by
  unfold seed
  split_ifs
  · exact mul_le_mul_right (heat_mono h t x) _
  · exact le_rfl

lemma action_mono (ha : 0 < a) (d) (h : (μ : Measure ℝ) ≤ ν) (hv : V ≤ W) :
    action a d μ V ≤ action a d ν W :=
  fun ω t x => add_le_add (seed_mono h a d t x) (lintegral_mono fun p =>
    mul_le_mul_right (jump_mono ha d p.2.2 (hv ω p.1 p.2.1)) _)

lemma iter_mono (ha : 0 < a) (d μ) : Monotone (iterate a d μ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact action_mono ha d (le_refl _) ih

theorem comparison (ha : 0 < a) (d) (h : (μ : Measure ℝ) ≤ ν) :
    limit a d μ ≤ limit a d ν := by
  have hu (n) : iterate a d μ n ≤ iterate a d ν n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact action_mono ha d h ih
  exact fun ω t x => iSup_mono fun n => hu n ω t x

lemma compare_pair (ha : 0 < a) (d μ) {ω₁ ω₂ : World} {η : Measure Mark}
    {s y z w : ℝ} (hle : z ≤ w) (h₁ : N ω₁ = η + Measure.dirac (s,y,z))
    (h₂ : N ω₂ = η + Measure.dirac (s,y,w)) (hv : V ω₁ ≤ V ω₂) :
    action a d μ V ω₁ ≤ action a d μ V ω₂ := by
  intro t x
  rw [action,action,h₁,h₂,lintegral_add_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac]
  refine add_le_add le_rfl (add_le_add (lintegral_mono fun q =>
    mul_le_mul_right (jump_mono ha _ _ (hv q.1 q.2.1)) _) ?_)
  have he : carry a d t x (s,y,z) = carry a d t x (s,y,w) := rfl
  rw [he]
  refine mul_le_mul_right ?_ _
  exact (jump_mono ha d z (hv s y)).trans
    (tsub_le_tsub_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _) _)

theorem mark_order (ha : 0 < a) (d μ ω s y) {z w : ℝ} (hle : z ≤ w) :
    limit a d μ (mark a ω (s,y,z)) ≤ limit a d μ (mark a ω (s,y,w)) := by
  have hu (n) : iterate a d μ n (mark a ω (s,y,z)) ≤ iterate a d μ n (mark a ω (s,y,w)) := by
    induction n with
    | zero => exact le_refl (0 : ℝ → ℝ → ℝ≥0∞)
    | succ n ih =>
      exact compare_pair (V := iterate a d μ n) (ω₁ := mark a ω (s,y,z))
        (ω₂ := mark a ω (s,y,w)) ha d μ hle
        (add_N (intensity a) ω (s,y,z)) (add_N (intensity a) ω (s,y,w)) ih
  exact fun t x => iSup_mono fun n => hu n t x

theorem fixed (ha : 0 < a) (d μ) : action a d μ (limit a d μ) = limit a d μ := by
  funext ω t x
  have h (n) : Measurable (fun p => carry a d t x p * pay a d (iterate a d μ n) ω p) :=
    (mcarry a d measurable_const measurable_const measurable_id').mul
      (mpay _ _ (miter _ _ _ _) measurable_const measurable_id')
  have hu : Monotone (fun n p => carry a d t x p * pay a d (iterate a d μ n) ω p) :=
    fun _ _ e p => mul_le_mul_right (jump_mono ha _ _ (iter_mono ha d μ e ω _ _)) _
  have he (p) : pay a d (limit a d μ) ω p = ⨆ n, pay a d (iterate a d μ n) ω p :=
    jump_sup ha _ _ _
  rw [action]
  simp_rw [he,ENNReal.mul_iSup]
  rw [lintegral_iSup h hu,ENNReal.add_iSup]
  exact (show Monotone (fun n => iterate a d μ n ω t x) from
    fun _ _ h => iter_mono ha _ _ h _ _ _).iSup_nat_add 1

end StableHeat.Cut
