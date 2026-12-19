import checks.ExceptionalCount

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

def monitored (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ t : ℝ) (w : Ω) :=
  deviation Q ℱ X Y ξ t w + t

lemma monitored_read (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ t : ℝ) :
    Measurable[ℱ t] (monitored Q ℱ X Y ξ t) := (m_deviation ..).add measurable_const

namespace PinnedLaw
variable [IsProbabilityMeasure Q] (B : PinnedLaw Q ℱ X Y ξ)
include B


lemma monitored_eq (ht : t ∈ Icc (0:ℝ) 1) :
    monitored Q ℱ X Y ξ t =ᵐ[Q] moment2 X Y ξ t := by
  filter_upwards [B.deviation_eq ht] with w hw
  rw [monitored,hw,sub_add_cancel]

/-- The adapted version of the normalized second moment is a
nonnegative submartingale of mean t on the whole unit interval. -/
theorem moment_submartingale :
    Submartingale (fun i : Icc (0:ℝ) 1 => monitored Q ℱ X Y ξ i)
      (⟨fun i => ℱ i.val,fun _ _ h => ℱ.mono h,fun i => ℱ.le i.val⟩ :
        Filtration (Icc (0:ℝ) 1) m) Q ∧
    ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ᵐ[Q] monitored Q ℱ X Y ξ t ∧
      (∫ w, monitored Q ℱ X Y ξ t w ∂Q) = t := by
  refine ⟨⟨fun _ => (monitored_read ..).stronglyMeasurable,?_,
    fun i => (B.moments i.2).1.congr (B.monitored_eq i.2).symm⟩,?_⟩
  · intro i j hij
    change monitored Q ℱ X Y ξ i ≤ᵐ[Q] Q[monitored Q ℱ X Y ξ j | ℱ i]
    filter_upwards [B.monitored_eq i.2,condExp_congr_ae (m := ℱ i) (B.monitored_eq j.2),
      B.transport2 i.2.1 hij j.2.2] with w hw hd hj
    exact hw.trans_le ((le_add_of_nonneg_right (sub_nonneg.mpr (show i.val ≤ j.val from hij))).trans_eq
      (hd.trans hj).symm)
  · intro t ht
    rw [integral_congr_ae (B.monitored_eq ht)]
    exact ⟨(B.monitored_eq ht).mono fun _ he => he.symm ▸ ENNReal.toReal_nonneg,
      (B.moments ht).2.1⟩

lemma pay (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc 0 t)
    (hA : MeasurableSet[ℱ s] A) (he : A ⊆ {w | c < monitored Q ℱ X Y ξ s w}) :
    Q.real A * c ≤ ∫ w in A, moment2 X Y ξ t w ∂Q := by
  have hu := (B.moments ht).1
  have hi := setIntegral_condExp (ℱ.le _) hu hA
  rw [← hi,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) integrable_condExp.integrableOn ?_
  have hb : monitored Q ℱ X Y ξ s ≤ᵐ[Q] Q[monitored Q ℱ X Y ξ t | ℱ s] :=
    B.moment_submartingale.1.condExp_ae_ge
      (show (⟨s,hs.1,hs.2.trans ht.2⟩ : Icc (0:ℝ) 1) ≤ ⟨t,ht⟩ from hs.2)
  filter_upwards [ae_restrict_mem (ℱ.le s _ hA),ae_restrict_of_ae hb,
    ae_restrict_of_ae (condExp_congr_ae (m := ℱ s) (B.monitored_eq ht))] with w hw hm hd
  have hh : c < monitored Q ℱ X Y ξ s w := he hw
  exact (hh.le.trans hm).trans_eq hd

lemma finite_max (ht : t ∈ Icc (0:ℝ) 1) (c : ℝ)
    (I : Finset ℝ) (hi : ∀ s ∈ I, s ∈ Icc 0 t) :
    Q.real (⋃ s ∈ I, {w | c < monitored Q ℱ X Y ξ s w}) * c ≤
      ∫ w in ⋃ s ∈ I, {w | c < monitored Q ℱ X Y ξ s w}, moment2 X Y ξ t w ∂Q := by
  classical
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have hr := hi r (Finset.mem_insert_self ..)
    have hk s (hs : s ∈ I) := hi s (Finset.mem_insert_of_mem hs)
    let E := ⋃ s ∈ I, {w | c < monitored Q ℱ X Y ξ s w}
    have hE : MeasurableSet[ℱ r] E := Finset.measurableSet_biUnion I (fun v hv =>
      ℱ.mono (hm v hv).le _ (measurableSet_lt measurable_const (monitored_read ..)))
    have hh := (measurableSet_lt (measurable_const (a := c))
      (monitored_read Q ℱ X Y ξ r)).diff hE
    have hd : Disjoint E ({w | c < monitored Q ℱ X Y ξ r w} \ E) := disjoint_sdiff_right
    have hn : IntegrableOn (moment2 X Y ξ t) E Q := (B.moments ht).1.integrableOn
    rw [Finset.set_biUnion_insert,union_comm,← union_sdiff_self,
      measureReal_union hd (ℱ.le _ _ hh) (measure_ne_top _ _) (measure_ne_top _ _),
      setIntegral_union hd (ℱ.le _ _ hh) hn (B.moments ht).1.integrableOn,add_mul]
    exact add_le_add (ih hk) (B.pay ht hr hh sdiff_subset)

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.moment_submartingale
#print axioms StableHeat.Growth.PinnedLaw.finite_max

