import checks.ExitPriceBound

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Summing over the first hit on a finite grid. The ordering on
observation times ensures that the previous event belongs to the past. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

variable {F : (ℝ × ℝ) × Ω → ℝ≥0∞}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "H₀" => Measure.withDensity (Laplace.jointLaw P X Y μ η a z h) F

def PriceControl (Q : Measure ((ℝ × ℝ) × Ω)) (F : (ℝ × ℝ) × Ω → ℝ≥0∞)
    (D : ℝ → Ω → ℝ) (z k : ℝ) : Prop :=
  ∀ᵐ b ∂Q, ∀ r ∈ Icc (0:ℝ) 1, r < b.1.1 → b.2 ∈ crossing D z k r →
    F b ≤ ENNReal.ofReal (fee r b.1.1)

theorem finite_consumption (q : Share H z) (hp : p a < 10/9) (hc : Envelope a C)
    (hh : 0 < h) (hn : 0 < Laplace.normGap μ η a z h)
    (hf : PriceControl G₀ F Mₜ z k)
    [IsFiniteMeasure H₀] (I : Finset ℝ) (hi : ∀ r ∈ I, r ∈ Icc (0:ℝ) 1) :
    (H₀).real (⋃ r ∈ I, tested r (crossing Mₜ z k r)) ≤
      80*C/Laplace.normGap μ η a z h * (Q₀).real (⋃ r ∈ I, crossing Mₜ z k r) := by
  classical
  let _ := q.prob
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have hr := hi r (Finset.mem_insert_self ..)
    have hu t (ht : t ∈ I) := hi t (Finset.mem_insert_of_mem ht)
    let D := crossing Mₜ z k
    let E := ⋃ v ∈ I, D v
    let B := ⋃ v ∈ I, tested v (D v)
    have hE : MeasurableSet[ℱ r] E := Finset.measurableSet_biUnion I
      (fun t hv => ℱ.mono (hm t hv).le _ (Share.crossing_read H (hu t hv).1 _ _))
    have he := (Share.crossing_read H hr.1 z k).diff hE
    have hd : Disjoint E (D r \ E) := disjoint_sdiff_right
    have hU : tested r (D r) ∪ B ⊆ B ∪ tested r (D r \ E) := by
      rintro b (⟨ht,hb⟩|hb)
      · by_cases hx : b.2 ∈ E
        · obtain ⟨t,hI,hD⟩ := mem_iUnion₂.mp hx
          exact Or.inl (mem_iUnion₂.mpr ⟨t,hI,(hm _ hI).trans ht,hD⟩)
        exact Or.inr ⟨ht,hb,hx⟩
      exact Or.inl hb
    have hv := tested_bound q hp hc hh hn hr he
      (hf.mono fun b hv hx => hv _ hr hx.1 hx.2.1)
    rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert,union_comm (crossing Mₜ z k r),
      show E ∪ D r = E ∪ (D r \ E) from union_sdiff_self.symm,measureReal_union hd (ℱ.le _ _ he) (measure_ne_top _ _)
      (measure_ne_top _ _),mul_add]
    exact (measureReal_mono hU).trans ((measureReal_union_le _ _).trans (add_le_add (ih hu) hv))

def beforeEnd (D : ℝ → Ω → ℝ) (z k : ℝ) :=
  {b : (ℝ × ℝ) × Ω | ∃ r ∈ Ico (0:ℝ) b.1.1, exp k*z < D r b.2}

lemma dense_hit {f : ℝ → ℝ} (hr : IsRightContinuous (fun r => f (max r 0)))
    (ht : t ≤ 1) (he : ∃ r ∈ Ico (0:ℝ) t, C < f r) :
    ∃ q : ℚ, checkTime 0 1 q < t ∧ C < f (checkTime 0 1 q) := by
  obtain ⟨r,hr',hs⟩ := he
  have hp : C < f (max r 0) := by rwa [max_eq_left hr'.1]
  obtain ⟨v,hv,hg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hr r).tendsto.eventually (lt_mem_nhds hp))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show r < v from hv) hr'.2)
  have hi : C < f (max (q:ℝ) 0) := hg ⟨hq,hq'.le.trans (min_le_left ..)⟩
  have hl := hr'.1.trans hq.le
  have hu := hq'.trans_le (min_le_right ..)
  rw [max_eq_left hl] at hi
  exact ⟨q,by simpa only [checkTime,max_eq_right hl,min_eq_right (hu.le.trans ht)]
    using (show (q:ℝ) < t ∧ C < f q from ⟨hu,hi⟩)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.finite_consumption
#print axioms StableHeat.Growth.Sampling.dense_hit

