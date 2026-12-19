import StableHeat.Drop.Right
import StableHeat.Chain.Center

/-! The conditional, continuous-time form of the downward excursion
bound (4.3). Measurability is obtained via a countable grid. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ}

variable [IsProbabilityMeasure Q]

namespace Backed
variable (W : Backed P ℱ Q D m₀)
include W

omit [IsProbabilityMeasure P] in
lemma past_finite (hs : s ∈ Icc (0:ℝ) 1) (c : ℝ) (hA : MeasurableSet[ℱ s] A)
    (I : Finset ℝ) (hi : ∀ r ∈ I, r ∈ Icc s 1) :
    Q.real (A ∩ ⋃ r ∈ I, breach D s c r) * m₀ ≤
      c*(∫ w in A ∩ ⋃ r ∈ I, breach D s c r, D s w ∂P) := by
  classical
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have he := hi r (Finset.mem_insert_self ..)
    have hk t (ht : t ∈ I) := hi t (Finset.mem_insert_of_mem ht)
    let E := A ∩ ⋃ v ∈ I, breach D s c v
    have hE : MeasurableSet[ℱ r] E := (ℱ.mono he.1 _ hA).inter
      (Finset.measurableSet_biUnion I (fun v hv => ℱ.mono (hm v hv).le _ (W.meas hs.1 (hk v hv) c)))
    have hh := ((ℱ.mono he.1 _ hA).inter (W.meas hs.1 he c)).diff hE
    have hd : Disjoint E ((A ∩ breach D s c r) \ E) := disjoint_sdiff_right
    rw [Finset.set_biUnion_insert,inter_union_distrib_left,union_comm,← union_sdiff_self,
      measureReal_union hd (ℱ.le _ _ hh) (measure_ne_top Q _) (measure_ne_top Q _),
      setIntegral_union hd (ℱ.le _ _ hh) (W.int _ hs).integrableOn (W.int _ hs).integrableOn,
      add_mul,mul_add]
    exact add_le_add (ih hk) (W.first hs.1 he hh (sdiff_subset.trans inter_subset_right))

omit [IsProbabilityMeasure P] in
lemma past_grid (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hc : 0 ≤ c)
    (hA : MeasurableSet[ℱ s] A) :
    Q.real (A ∩ ⋃ q : ℚ, breach D s c (checkTime s t q)) ≤ c * Q.real A := by
  classical
  let E (I : Finset ℚ) := A ∩ ⋃ r ∈ I.image (checkTime s t), breach D s c r
  have hi (I : Finset ℚ) : Q.real (E I) ≤ c * Q.real A := by
    have hh : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
    have hb r (hr : r ∈ I.image (checkTime s t)) : r ∈ Icc s 1 := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
      exact Icc_subset_Icc_right ht (check_mem hst q)
    refine le_of_mul_le_mul_right ((W.past_finite hh c hA _ hb).trans ?_) W.pos
    rw [W.event s hh A hA,mul_assoc,div_mul_cancel₀ _ W.pos.ne']
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (W.int _ hh).integrableOn
      (ae_restrict_of_ae (W.nn _ hh)) (Eventually.of_forall (fun _ h => h.1))) hc
  have hm : Monotone E := by
    intro I K h w hw
    obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw.2
    exact ⟨hw.1,mem_iUnion₂.mpr ⟨r,Finset.image_mono _ h hr,hω⟩⟩
  refine le_trans (measureReal_mono (s₂ := ⋃ I, E I) ?_) (le_of_tendsto
    ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp (tendsto_measure_iUnion_atTop (μ := Q) hm))
    (Eventually.of_forall hi))
  rintro w ⟨hw,hb⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨{q},hw,mem_iUnion₂.mpr
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),hq⟩⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma grid_meas (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (c) :
    MeasurableSet (⋃ q : ℚ, breach D s c (checkTime s t q)) :=
  MeasurableSet.iUnion fun q => ℱ.le _ _ (W.meas hs (Icc_subset_Icc_right ht (check_mem hst q)) c)

omit [IsProbabilityMeasure P] in
lemma grid_conditional (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hc : 0 ≤ c) :
    Q[(⋃ q : ℚ, breach D s c (checkTime s t q)).indicator (fun _ => (1:ℝ)) | ℱ s]
      ≤ᵐ[Q] fun _ => c := by
  have hm := W.grid_meas hs hst ht c
  refine past_le stronglyMeasurable_condExp.measurable measurable_const
    integrable_condExp (integrable_const _) ?_
  intro A hA
  rw [setIntegral_condExp (ℱ.le _) ((integrable_const _).indicator hm) hA,
    setIntegral_indicator hm,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,
    mul_comm (Q.real A)]
  exact W.past_grid hs hst ht hc hA

omit [IsProbabilityMeasure P] in
lemma positive (ht : t ∈ Icc (0:ℝ) 1) : ∀ᵐ w ∂Q, 0 < D t w := by
  have hm := measurableSet_le (W.read _ ht) (measurable_const (a := (0:ℝ)))
  have hi := W.event t ht _ hm
  have he : (∫ w in {w | D t w ≤ 0}, D t w ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (W.nn _ ht),ae_restrict_mem (ℱ.le _ _ hm)] with w hv hw
    exact le_antisymm hw hv
  rw [he,zero_div] at hi
  rw [ae_iff]
  simpa only [not_lt] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hi)

omit [IsProbabilityMeasure P] in
lemma uniform_positive :
    ∀ᵐ w ∂Q, ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ D r w := by
  let A := {w | ¬∃ δ > 0, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ D r w}
  suffices Q.real A ≤ 0 from ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm this measureReal_nonneg))
  apply le_of_forall_pos_le_add
  intro ε hε
  have he := (Likely.all (W.positive ⟨le_rfl,zero_le_one⟩)).and
    (W.down (s := 0) le_rfl zero_le_one le_rfl hε.le)
  exact he.mono (p₂ := fun w => ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ D r w)
    (fun _ h => ⟨_,mul_pos hε h.1,h.2⟩)

end Backed

def logFall (D : ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :=
  sSup ((fun r => log (D s w / D r w)) '' Icc s t)

omit m [IsProbabilityMeasure P] in
lemma logFall_gt {w : Ω} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hr : IsRightContinuous (fun r => D (max r 0) w))
    (hp : ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ D r w) (b : ℝ) :
    b < logFall D s t w ↔ w ∈ ⋃ q : ℚ, breach D s (exp (-b)) (checkTime s t q) := by
  obtain ⟨δ,hδ,hd⟩ := hp
  have ps := hδ.trans_le (hd _ ⟨hs,hst.trans ht⟩)
  have pd (r) (h : r ∈ Icc s t) := hd r (Icc_subset_Icc hs ht h)
  have eq (r) (h : r ∈ Icc s t) :
      b < log (D s w / D r w) ↔ D r w < exp (-b)*D s w := by
    have pp := hδ.trans_le (pd r h)
    rw [lt_log_iff_exp_lt (div_pos ps pp),lt_div_iff₀ pp,exp_neg,← div_eq_inv_mul,
      lt_div_iff₀ (exp_pos _),mul_comm]
  have hb : BddAbove ((fun r => log (D s w / D r w)) '' Icc s t) := by
    use log (D s w / δ)
    rintro y ⟨r,h,rfl⟩
    exact Real.log_le_log (div_pos ps (hδ.trans_le (pd _ h)))
      (div_le_div_of_nonneg_left ps.le hδ (pd _ h))
  rw [logFall,lt_csSup_iff hb ((nonempty_Icc.mpr hst).image _)]
  constructor
  · rintro ⟨y,⟨r,h,rfl⟩,hy⟩
    by_contra hn
    apply ((eq r h).mp hy).not_ge
    refine check_right (f := fun v => D v w) hs h hr fun q => le_of_not_gt fun h' => ?_
    exact hn (mem_iUnion.mpr ⟨q,h'⟩)
  intro hw
  obtain ⟨q,hq⟩ := mem_iUnion.mp hw
  exact ⟨_,⟨_,check_mem hst q,rfl⟩,(eq _ (check_mem hst q)).mpr hq⟩

omit [IsProbabilityMeasure P] in
theorem Backed.down_conditional (W : Backed P ℱ Q D m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (b : ℝ) :
    NullMeasurableSet {w | b < logFall D s t w} Q ∧
    Q[({w | b < logFall D s t w}).indicator (fun _ => (1:ℝ)) | ℱ s]
      ≤ᵐ[Q] fun _ => exp (-b) := by
  have he : {w | b < logFall D s t w} =ᵐ[Q]
      ⋃ q : ℚ, breach D s (exp (-b)) (checkTime s t q) := by
    filter_upwards [W.right,W.uniform_positive] with w hw hp
    exact logFall_gt hs hst ht hw hp b
  refine ⟨⟨_,W.grid_meas hs hst ht _,he⟩,?_⟩
  exact (condExp_congr_ae (m := ℱ s) (indicator_ae_eq_of_ae_eq_set (f := fun _ => (1:ℝ)) he)).le.trans
    (W.grid_conditional hs hst ht (exp_pos _).le)

/-- Equation (4.3) for the mass difference of the ordered pair. -/
theorem Share.down_conditional (h : Share H m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (b : ℝ) :
    let Q₀ := shifted P X Y m₀
    (∀ᵐ w ∂Q₀, ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ capital X Y r w) ∧
    NullMeasurableSet {w | b < logFall (capital X Y) s t w} Q₀ ∧
    Q₀[({w | b < logFall (capital X Y) s t w}).indicator (fun _ => (1:ℝ)) | ℱ s]
      ≤ᵐ[Q₀] fun _ => exp (-b) := by
  let _ := h.prob
  exact ⟨h.backed.uniform_positive,h.backed.down_conditional hs hst ht b⟩

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.down_conditional

