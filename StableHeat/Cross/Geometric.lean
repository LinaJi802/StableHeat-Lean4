import StableHeat.Cross.Hit

/-! A geometric bound for repeated upcrossings of a nonnegative closed martingale. -/
noncomputable section
namespace StableHeat.Cross
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {D : Set ℝ} {E C : ℝ → Set Ω} {A : Set Ω} {s t u v a b : ℝ}
  {g : Ω → ℝ} {Y : ℝ → Ω → ℝ}


def up (Y : ℝ → Ω → ℝ) (b t : ℝ) := {w | b ≤ Y t w}
def down (Y : ℝ → Ω → ℝ) (a t : ℝ) := {w | Y t w ≤ a}

structure Fair (P : Measure Ω) (ℱ : Filtration ℝ m) (D : Set ℝ)
    (Y : ℝ → Ω → ℝ) (g : Ω → ℝ) : Prop where
  count : D.Countable
  adapt : ∀ t ∈ D, Measurable[ℱ t] (Y t)
  int : ∀ t ∈ D, Integrable (Y t) P
  term : Integrable g P
  nn : ∀ w, 0 ≤ g w
  mean : ∀ t ∈ D, ∀ A, MeasurableSet[ℱ t] A → (∫ w in A, Y t w ∂P) = ∫ w in A, g w ∂P

def cycles (D : Set ℝ) (Y : ℝ → Ω → ℝ) (a b : ℝ) : ℕ → ℝ → Set Ω
  | 0 => fun _ => univ
  | n+1 => hit D (down Y a) (hit D (up Y b) (cycles D Y a b n))

omit m in
lemma cycles_anti (D : Set ℝ) (Y : ℝ → Ω → ℝ) (a b) (n) :
    Antitone (cycles D Y a b n) := by
  cases n with
  | zero => exact fun _ _ _ => Subset.rfl
  | succ n => exact anti _ _ _

namespace Fair
variable (h : Fair P ℱ D Y g)
include h

omit [IsProbabilityMeasure P] in
lemma mup (b) : ∀ t ∈ D, MeasurableSet[ℱ t] (up Y b t) :=
  fun t ht => measurableSet_le measurable_const (h.adapt t ht)
omit [IsProbabilityMeasure P] in
lemma mdown (a) : ∀ t ∈ D, MeasurableSet[ℱ t] (down Y a t) :=
  fun t ht => measurableSet_le (h.adapt t ht) measurable_const

lemma rise {k : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hc : Antitone C)
    (he : ∀ t, ∀ A, MeasurableSet[ℱ t] A → P.real (A ∩ C t) ≤ k * P.real A)
    (hA : MeasurableSet[ℱ s] A) :
    P.real (A ∩ hit D (up Y b) C s) ≤ (k/b) * ∫ w in A, g w ∂P := by
  rw [← integral_const_mul]
  refine hit_bound h.count (h.mup b) hc (h.term.const_mul _)
    (fun w => mul_nonneg (div_nonneg hk hb.le) (h.nn w)) (fun t ht B hB hu => ?_) hA
  rw [integral_const_mul,← h.mean t ht B hB]
  have hv : (∫ _ in B, b ∂P) ≤ ∫ w in B, Y t w ∂P :=
    setIntegral_mono_on (integrable_const _).integrableOn (h.int t ht).integrableOn
      (ℱ.le _ _ hB) (fun _ hw => hu hw)
  rw [setIntegral_const,smul_eq_mul] at hv
  refine (he t B hB).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (div_nonneg hk hb.le)))
  exact le_of_eq (by field_simp)

lemma maximal (hb : 0 < b) (s) :
    P.real (hit D (up Y b) (fun _ => univ) s) ≤ (1/b) * ∫ w, g w ∂P := by
  simpa using h.rise zero_le_one hb (show Antitone (fun _ : ℝ => (univ : Set Ω)) from
    fun _ _ _ => Subset.rfl) (fun _ _ _ => by simp) (s := s) MeasurableSet.univ

lemma geometric (ha : 0 < a) (hb : 0 < b) (n : ℕ) (s) (A) (hA : MeasurableSet[ℱ s] A) :
    P.real (A ∩ cycles D Y a b n s) ≤ (a/b)^n * P.real A := by
  induction n generalizing s A with
  | zero => simp [cycles]
  | succ n ih =>
    rw [cycles,mul_comm,← smul_eq_mul,← setIntegral_const]
    refine hit_bound h.count (h.mdown a) (anti _ _ _) (integrable_const _)
      (fun _ => by positivity) (fun t ht B hB hd => ?_) hA
    refine (h.rise (pow_nonneg (div_nonneg ha.le hb.le) n) hb
      (cycles_anti _ _ _ _ _) ih hB).trans ?_
    have hv : (∫ w in B, Y t w ∂P) ≤ ∫ _ in B, a ∂P :=
      setIntegral_mono_on (h.int t ht).integrableOn (integrable_const _).integrableOn
        (ℱ.le _ _ hB) (fun _ hw => hd hw)
    rw [← h.mean t ht B hB,setIntegral_const,smul_eq_mul]
    rw [setIntegral_const,smul_eq_mul] at hv
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (a/b)^n/b)).trans_eq ?_
    rw [pow_succ]
    ring

lemma finite (ha : 0 < a) (hab : a < b) (s) :
    ∀ᵐ w ∂P, ¬ ∀ n, w ∈ cycles D Y a b n s := by
  apply ae_iff.mpr
  simp only [not_not]
  suffices (P {w | ∀ n, w ∈ cycles D Y a b n s}).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp this).resolve_right (measure_ne_top _ _)
  refine le_antisymm (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ha.le (ha.trans hab).le) ((div_lt_one (ha.trans hab)).mpr hab)) fun n => ?_)
    ENNReal.toReal_nonneg
  have he := h.geometric ha (ha.trans hab) n s _ MeasurableSet.univ
  rw [univ_inter,probReal_univ,mul_one] at he
  exact (measureReal_mono (μ := P) (s₁ := {w | ∀ i, w ∈ cycles D Y a b i s}) (s₂ := cycles D Y a b n s) (fun _ hw => hw n)).trans he

lemma rational (s) :
    ∀ᵐ w ∂P, ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → ¬ ∀ n, w ∈ cycles D Y a b n s :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun ha =>
    ae_all_iff.mpr fun hb => h.finite ha hb s

end Fair
end StableHeat.Cross
