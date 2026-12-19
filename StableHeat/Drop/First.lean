import StableHeat.Steps.Centered

/-! An elementary first crossing argument for a law with time-dependent densities. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


variable {Q : Measure Ω} [IsProbabilityMeasure Q]

structure Backed (P : Measure Ω) (ℱ : Filtration ℝ m) (Q : Measure Ω)
    (D₀ : ℝ → Ω → ℝ) (m₀ : ℝ) : Prop where
  pos : 0 < m₀
  read : ∀ t ∈ Icc (0:ℝ) 1, Measurable[ℱ t] (D₀ t)
  nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ᵐ[P] D₀ t
  int : ∀ t ∈ Icc (0:ℝ) 1, Integrable (D₀ t) P
  mean : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, D₀ t ω ∂P) = m₀
  event : ∀ t ∈ Icc (0:ℝ) 1, ∀ A, MeasurableSet[ℱ t] A →
    Q.real A = (∫ ω in A, D₀ t ω ∂P)/m₀
  right : ∀ᵐ ω ∂Q, IsRightContinuous (fun t => D₀ (max t 0) ω)

omit m in
lemma capital_right {ω : Ω} (hx : IsCadlag (fun t => X (max t 0) ω))
    (hy : IsCadlag (fun t => Y (max t 0) ω)) :
    IsRightContinuous (fun t => capital X Y (max t 0) ω) :=
  fun r => ((hx.continuous_comp mass_cont).isRightContinuous r).sub
    ((hy.continuous_comp mass_cont).isRightContinuous r)

lemma Share.backed (q₀ : Share H m₀) :
    Backed P ℱ (shifted P X Y m₀) (capital X Y) m₀ := by
  refine ⟨q₀.positive,fun _ ht => H.cap_read ht.1,fun _ ht => H.capital_nn ht,
    fun _ ht => H.cap_int ht,fun _ ht => q₀.avg ht,fun _ ht _ hA => q₀.event ht hA,?_⟩
  exact Share.ae ((H.high.cadlag.and H.low.cadlag).mono (fun ω h => capital_right h.1 h.2))

def breach (D₀ : ℝ → Ω → ℝ) (s c r : ℝ) := {ω | D₀ r ω < c*D₀ s ω}

namespace Backed
variable (W₀ : Backed P ℱ Q D₀ m₀)
include W₀

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma meas (hs : 0 ≤ s) (hr : r ∈ Icc s 1) (c) :
    MeasurableSet[ℱ r] (breach D₀ s c r) :=
  measurableSet_lt (W₀.read _ ⟨hs.trans hr.1,hr.2⟩)
    (measurable_const.mul ((W₀.read _ ⟨hs,hr.1.trans hr.2⟩).mono (ℱ.mono hr.1) le_rfl))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma first (hs : 0 ≤ s) (hr : r ∈ Icc s 1) (hA : MeasurableSet[ℱ r] A)
    (he : A ⊆ breach D₀ s c r) :
    Q.real A * m₀ ≤ c*(∫ ω in A, D₀ s ω ∂P) := by
  have hn : r ∈ Icc (0:ℝ) 1 := ⟨hs.trans hr.1,hr.2⟩
  rw [W₀.event _ hn _ hA,div_mul_cancel₀ _ W₀.pos.ne',← integral_const_mul]
  exact setIntegral_mono_on (W₀.int _ hn).integrableOn
    ((W₀.int _ ⟨hs,hr.1.trans hr.2⟩).const_mul _).integrableOn (ℱ.le _ _ hA)
    (fun ω hw => le_of_lt (he hw))

omit [IsProbabilityMeasure P] in
lemma finite (hs : s ∈ Icc (0:ℝ) 1) (c : ℝ)
    (I : Finset ℝ) (hi : ∀ r ∈ I, r ∈ Icc s 1) :
    Q.real (⋃ r ∈ I, breach D₀ s c r) * m₀ ≤
      c*(∫ ω in ⋃ r ∈ I, breach D₀ s c r, D₀ s ω ∂P) := by
  classical
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have he := hi r (Finset.mem_insert_self ..)
    have hk t (ht : t ∈ I) := hi t (Finset.mem_insert_of_mem ht)
    let E := ⋃ v ∈ I, breach D₀ s c v
    have hE : MeasurableSet[ℱ r] E := Finset.measurableSet_biUnion I (fun v hv =>
      ℱ.mono (hm v hv).le _ (W₀.meas hs.1 (hk v hv) c))
    have hh := (W₀.meas hs.1 he c).diff hE
    have hd : Disjoint E (breach D₀ s c r \ E) := disjoint_sdiff_right
    rw [Finset.set_biUnion_insert,union_comm,← union_sdiff_self,measureReal_union hd (ℱ.le _ _ hh)
        (measure_ne_top Q _) (measure_ne_top Q _),
      setIntegral_union hd (ℱ.le _ _ hh) (W₀.int _ hs).integrableOn (W₀.int _ hs).integrableOn,
      add_mul,mul_add]
    exact add_le_add (ih hk) (W₀.first hs.1 he hh sdiff_subset)

end Backed
end StableHeat.Growth
