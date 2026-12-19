import checks.Transport

/-! Passage from bounded tests to arbitrary nonnegative Borel tests.
All nonnegative integrals and the conditional expectation use ℝ≥0∞,
so neither a hidden integrability condition nor finiteness is imposed. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a d s t : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {F : ℝ → ℝ≥0∞} {V : ℕ → ℝ → ℝ}

def positiveHeat (r : ℝ) (F : ℝ → ℝ≥0∞) (x : ℝ) :=
  ∫⁻ y, F (x + √r * y) ∂Form.m

def normalizedPositive (X Y : Path Ω) (F : ℝ → ℝ≥0∞) (t : ℝ) (w : Ω) :=
  (∫⁻ y, F y ∂((X t w : Measure ℝ) - (Y t w : Measure ℝ))) /
    ENNReal.ofReal (capital X Y t w)

structure Ascending (V : ℕ → ℝ → ℝ) (F : ℝ → ℝ≥0∞) : Prop where
  data : ∀ n, Data (V n)
  mono : Monotone V
  sup : ∀ x, F x = ⨆ n, ENNReal.ofReal (V n x)

lemma ascends (hF : Measurable F) : ∃ V, Ascending V F := by
  let V := fun (n : ℕ) (x : ℝ) => (F x ⊓ (n:ℝ≥0∞)).toReal
  have hb (n : ℕ) (x : ℝ) : F x ⊓ (n:ℝ≥0∞) ≠ ∞ :=
    ((inf_le_right : F x ⊓ (n:ℝ≥0∞) ≤ _).trans_lt (ENNReal.natCast_ne_top n).lt_top).ne
  refine ⟨V,?_,?_,?_⟩
  · intro n
    have hm : Measurable (V n) :=
      (hF.inf measurable_const).ennreal_toReal
    refine ⟨BB.of_nonneg hm (fun _ => ENNReal.toReal_nonneg) (C := n) ?_,
      fun _ => ENNReal.toReal_nonneg⟩
    intro x
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (inf_le_right (a := F x))
  · intro i j hij x
    exact ENNReal.toReal_mono (hb j x) (inf_le_inf_left _ (Nat.cast_le.mpr hij))
  intro x
  simp only [V,ENNReal.ofReal_toReal (hb _ _),← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]

lemma Ascending.heat (hV : Ascending V F) (r : ℝ) :
    Ascending (fun n => Heat.P r (V n)) (positiveHeat r F) := by
  refine ⟨fun n => (hV.data n).propagate _,?_,?_⟩
  · intro i j hij x
    exact integral_mono ((hV.data i).toBB.integral _ _) ((hV.data j).toBB.integral _ _)
      (fun _ => hV.mono hij _)
  intro x
  let W := fun (n : ℕ) (y : ℝ) => ENNReal.ofReal (V n (x + √r*y))
  have hm (n) : Measurable (W n) :=
    ((hV.data n).meas.comp (show Measurable (fun y : ℝ => x + √r*y) by fun_prop)).ennreal_ofReal
  have hh : Monotone W := fun _ _ hij _ => ENNReal.ofReal_mono (hV.mono hij _)
  unfold positiveHeat
  simp_rw [hV.sup]
  rw [lintegral_iSup hm hh]
  refine iSup_congr fun n => ?_
  exact (ofReal_integral_eq_lintegral_ofReal ((hV.data n).toBB.integral r x)
    (ae_of_all _ fun _ => (hV.data n).nn _)).symm

variable [IsProbabilityMeasure Q]

namespace HeatPair
variable (B : HeatPair P ℱ Q X Y m₀)
include B
omit [IsProbabilityMeasure P] in
lemma increasing (ht : t ∈ Icc (0:ℝ) 1) (hV : Ascending V F) :
    ∀ᵐ w ∂Q, Monotone (fun n => ENNReal.ofReal (normalizedTest X Y (V n) t w)) := by
  filter_upwards [B.orderQ,B.weight.positive ht] with w ho hp
  intro i j hij
  refine ENNReal.ofReal_mono (div_le_div_of_nonneg_right ?_ hp.le)
  rw [difference_integral (ho _ ht) (hV.data i).toBB,
    difference_integral (ho _ ht) (hV.data j).toBB]
  exact integral_mono (hV.data i).integrable (hV.data j).integrable (hV.mono hij)

omit [IsProbabilityMeasure P] in
lemma represent (ht : t ∈ Icc (0:ℝ) 1) (hV : Ascending V F) :
    normalizedPositive X Y F t =ᵐ[Q]
      fun w => ⨆ n, ENNReal.ofReal (normalizedTest X Y (V n) t w) := by
  filter_upwards [B.orderQ,B.weight.positive ht] with w ho hp
  let W := fun (n : ℕ) (y : ℝ) => ENNReal.ofReal (V n y)
  have hm (n) : Measurable (W n) := (hV.data n).meas.ennreal_ofReal
  have hh : Monotone W := fun _ _ hij _ => ENNReal.ofReal_mono (hV.mono hij _)
  unfold normalizedPositive
  simp_rw [hV.sup]
  rw [lintegral_iSup hm hh,ENNReal.div_eq_inv_mul,ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  rw [normalizedTest,difference_integral (ho _ ht) (hV.data n).toBB,
    ENNReal.ofReal_div_of_pos hp,ENNReal.div_eq_inv_mul,
    ofReal_integral_eq_lintegral_ofReal (hV.data n).integrable
      (ae_of_all _ (hV.data n).nn)]

omit [IsProbabilityMeasure P] in
lemma set_sup (ht : t ∈ Icc (0:ℝ) 1) (hV : Ascending V F) (A : Set Ω) :
    (∫⁻ w in A, ⨆ n, ENNReal.ofReal (normalizedTest X Y (V n) t w) ∂Q) =
    ⨆ n, ENNReal.ofReal (∫ w in A, normalizedTest X Y (V n) t w ∂Q) := by
  rw [lintegral_iSup_ae (fun n =>
    ((B.read ht (hV.data n).toBB).mono (ℱ.le _) le_rfl).ennreal_ofReal)
      (fun n => ae_restrict_of_ae ((B.increasing ht hV).mono fun _ h => h (Nat.le_succ n)))]
  refine iSup_congr fun n => ?_
  refine (ofReal_integral_eq_lintegral_ofReal (B.integrable ht (hV.data n).toBB).integrableOn
    (ae_restrict_of_ae ?_)).symm
  filter_upwards [B.orderQ,B.weight.positive ht] with w ho hp
  exact div_nonneg (nonneg (ho _ ht) (hV.data n)) hp.le

omit [IsProbabilityMeasure P] in
lemma positive_identity (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hF : Measurable F)
    (he : ∀ f, Data f → ∀ A, MeasurableSet[ℱ s] A →
      (∫ w in A, difference (X t w) (Y t w) f ∂P) =
        ∫ w in A, difference (X s w) (Y s w) (Heat.P (t-s) f) ∂P) :
    Q⁻[normalizedPositive X Y F t | ℱ s] =ᵐ[Q] normalizedPositive X Y (positiveHeat (t-s) F) s := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  obtain ⟨V,hV⟩ := ascends hF
  have hw := hV.heat (t-s)
  refine (condLExp_congr_ae (B.represent ht' hV)).trans (EventuallyEq.trans ?_
    (B.represent hs' hw).symm)
  refine (ae_eq_condLExp (ℱ.le _) Q _
    (Measurable.iSup fun n => (B.read hs' (hw.data n).toBB).ennreal_ofReal) ?_).symm
  intro A hA
  rw [B.set_sup hs' hw A,B.set_sup ht' hV A]
  refine iSup_congr fun n => ?_
  rw [B.change_measure hs' (hw.data n).toBB hA,
    B.change_measure ht' (hV.data n).toBB (ℱ.mono hst _ hA),he _ (hV.data n) A hA]
end HeatPair

/-- The nonnegative extension in (4.2). -/
theorem Share.positive_heat (W : Share H m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hF : Measurable F) :
    let Q₀ := shifted P X Y m₀
    Q₀⁻[normalizedPositive X Y F t | ℱ s] =ᵐ[Q₀]
      normalizedPositive X Y (positiveHeat (t-s) F) s := by
  let _ := W.prob
  exact W.asPair.positive_identity hs hst ht hF (fun _ hf _ hA => H.diff_set hs hst ht hA hf)

open Cloud Cut
/-- The nonnegative extension in (3.20). -/
theorem cutoff_positive_heat (G : Couple a d μ η m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hF : Measurable F) :
    let Q₀ := biased a d μ η m₀
    let π₀ := normalizedPositive (state a d μ) (state a d η)
    Q₀⁻[π₀ F t | Cloud.flow a s] =ᵐ[Q₀] π₀ (positiveHeat (t-s) F) s := by
  let _ := G.prob
  exact (CutPair G).positive_identity hs hst ht hF
    (fun _ hf _ hA => heat_tested G.ha G.hd μ η hf.toBB hs hst hA)

/-- Equation (3.4) with the conditional expectation in the original noise filtration. -/
theorem cutoff_conditional (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    (Cloud.base a)[(fun w => SPDE.eval (state a d μ t w) f) | Cloud.flow a s] =ᵐ[Cloud.base a]
      fun w => SPDE.eval (state a d μ s w) (Heat.P (t-s) f) := by
  have hm := (SPDE.eval_meas (hf.propagate (t-s))).comp (Cut.adapted a d μ s)
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((Cloud.flow a).le _)
    (eval_int ha hd μ (hs.trans hst) hf)
    (fun _ _ _ => (eval_int ha hd μ hs (hf.propagate (t-s))).integrableOn)
    (fun _ hA _ => (heat_set ha hd μ hs hst hf hA).symm) hm.aestronglyMeasurable).symm

lemma cutoff_origin (G : Couple a d μ η m₀) {x : ℝ} (hx : Pin μ η m₀ x)
    (ht : t ∈ Icc (0:ℝ) 1) (hf : Data f) :
    (∫ w, normalizedTest (state a d μ) (state a d η) f t w ∂biased a d μ η m₀) =
      Heat.P t f x := by
  let _ := G.prob
  have he := (CutPair G).change_measure ht hf.toBB MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at he
  exact he.trans (by
    change (∫ w, tested a d μ η f t w ∂Cloud.base a)/m₀ = _
    rw [expected_test G.ha G.hd μ η hf.toBB ht.1,hx _ (hf.propagate _),
      mul_div_cancel_left₀ _ G.pos.ne'])

/-- The initial difference is concentrated at x. No background measure
occurs on the right hand side. -/
theorem cutoff_positive_origin (G : Couple a d μ η m₀) {x : ℝ} (hx : Pin μ η m₀ x)
    (ht : t ∈ Icc (0:ℝ) 1) (hF : Measurable F) :
    (∫⁻ w, normalizedPositive (state a d μ) (state a d η) F t w ∂biased a d μ η m₀) =
      positiveHeat t F x := by
  let _ := G.prob
  obtain ⟨V,hV⟩ := ascends hF
  have he := (CutPair G).set_sup ht hV univ
  simp only [Measure.restrict_univ] at he
  rw [lintegral_congr_ae ((CutPair G).represent ht hV),he,(hV.heat t).sup x]
  exact iSup_congr fun n => congrArg ENNReal.ofReal (cutoff_origin G hx ht (hV.data n))

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.positive_heat
#print axioms StableHeat.Growth.cutoff_positive_heat

#print axioms StableHeat.Growth.cutoff_conditional
#print axioms StableHeat.Growth.cutoff_positive_origin

