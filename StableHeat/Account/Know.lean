import StableHeat.Factor.Action

/-! Joint measurability of the scores and predictability of the loss rates. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}


section
variable {S : Type*} [MeasurableSpace S] {F G U V : S → ℝ → ℝ}

lemma mPair (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U)) :
    Measurable (fun w => pair (U w) (F w)) :=
  Heat.param_integral (hu.mul hf)
lemma mSpread (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U))
    (hv : Measurable (Function.uncurry V)) : Measurable (fun w => spread (F w) (U w) (V w)) :=
  (mPair hf hu).sub (mPair hf hv)

lemma mSlope (δ) (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U))
    (hv : Measurable (Function.uncurry V)) :
    Measurable (fun w => slope δ (spread (F w) (U w) (V w))) := by
  have h := (mSpread hf hu hv).neg.exp
  exact h.div (measurable_const.add (measurable_const.sub h))

lemma mCost (a b δ) (hf : Measurable (Function.uncurry F)) (hu : Measurable (Function.uncurry U))
    (hv : Measurable (Function.uncurry V)) :
    Measurable (fun w => intensityAt a b δ (F w) (U w) (V w)) := by
  have h := (mSlope δ hf hu hv).comp (show Measurable (Prod.fst : S × ℝ → S) from measurable_fst)
  have he := (hv.pow_const (1/a))
  have hi := (hu.pow_const (1/a)).sub he
  have hz := (price_meas a b).comp (h.prodMk ((hf.mul he).prodMk (hf.mul hi)))
  exact (hz.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma mBonus (a b δ) (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hu : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry V)) :
    Measurable (fun w => premium a b δ (F w) (G w) (U w) (V w)) := by
  have h := (mSlope δ hf hu hv).comp (show Measurable (Prod.fst : S × ℝ → S) from measurable_fst)
  have he := hv.pow_const (1/a)
  have hi := (hu.pow_const (1/a)).sub he
  have hz := (fee_meas a b).comp (h.prodMk ((hf.mul he).prodMk ((hf.mul hi).prodMk (hg.mul he))))
  exact (hz.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end

omit [IsProbabilityMeasure P] in
lemma pred_cost (a b δ) (hf : Measurable (Function.uncurry F))
    (hu : Predictable ℱ u) (hv : Predictable ℱ u') : Past ℱ (cost a b δ F u u') := by
  have ht := past_time ℱ
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  exact mCost a b δ (F := fun p : ℝ × Ω => F p.1) (U := fun p => u p.1 p.2)
    (V := fun p => u' p.1 p.2) (hf.comp ((ht.comp measurable_fst).prodMk measurable_snd)) hu hv

omit [IsProbabilityMeasure P] in
lemma bonus_meas (a b δ) (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hu : Predictable ℱ u) (hv : Predictable ℱ u') : Measurable (bonus a b δ F G u u') :=
  mBonus a b δ (F := fun p : Ω × ℝ => F p.2) (G := fun p => G p.2)
    (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (uncurried hu) (uncurried hv)

omit [IsProbabilityMeasure P] in
lemma current_meas (δ b) (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hu : Predictable ℱ u) (hv : Predictable ℱ u') : Measurable (current δ b F G u u') := by
  have hs := mSpread (F := fun p : Ω × ℝ => F p.2)
    (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (uncurried hu) (uncurried hv)
  have hh := mPair (F := fun p : Ω × ℝ => G p.2)
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (uncurried hv)
  exact hh.neg.exp.mul ((measurable_const.add (measurable_const.sub hs.neg.exp)).pow_const b)

lemma gap_bd (δ x : ℝ) : gap δ x ≤ δ+1 := add_le_add_right (sub_le_self _ (exp_pos _).le) _
lemma tilt_pos (b : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (y) : 0 < tilt δ b x y :=
  mul_pos (exp_pos _) (rpow_pos_of_pos (gap_pos hd hx) _)
lemma tilt_bd (hb : Mode b) (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |tilt δ b x y| ≤ (δ+1)^b := by
  rw [abs_of_pos (tilt_pos b hd hx y)]
  exact (mul_le_of_le_one_left (rpow_nonneg (gap_pos hd hx).le _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hy))).trans
    (rpow_le_rpow (gap_pos hd hx).le (gap_bd _ _) hb.pos.le)

namespace Twin

omit [IsProbabilityMeasure P] in
lemma read (H : Twin N μ η X Y u u') (δ b) (hF : Absorbs a T F)
    (hG : Absorbs a T G) (hr : r ∈ Icc 0 T) : Measurable[ℱ r] (score δ b F G X Y r) := by
  have hf := eval_meas (hF.data hr).toBB
  have hh := (hf.comp (H.high.adapted _ hr.1)).sub (hf.comp (H.low.adapted _ hr.1))
  have hk := (eval_meas (hG.data hr).toBB).comp (H.low.adapted _ hr.1)
  exact hk.neg.exp.mul ((measurable_const.add (measurable_const.sub hh.neg.exp)).pow_const b)

lemma driver (H : Twin N μ η X Y u u') (hF : Absorbs a T F) (hG : Absorbs a T G)
    (hw : ∀ r ∈ Icc s t, F r ≤ G r) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hT : t ≤ T)
    (hb : Mode b) (hd : 0 < δ) :
    Driver P ℱ s t (score δ b F G X Y) (current δ b F G u u') (velocity a b δ F G u u') := by
  have hu := H.high.predictable
  have hv := H.low.predictable
  have hc := current_meas δ b hF.1 hG.1 hu hv
  have he := H.balance hF hG hw hs hst ht hT (A := univ) MeasurableSet.univ hb hd
  rw [Measure.restrict_univ] at he
  refine ⟨hst,fun _ hr => H.read _ _ hF hG (Icc_subset_Icc hs hT hr),
    ⟨(δ+1)^b,by positivity,?_⟩,hc,H.quote_eq hs ht _ _ _ _,
    (hc.mul (((pred_cost a b δ hF.1 hu hv).meas).add (bonus_meas a b δ hF.1 hG.1 hu hv))).neg,
    he.int,fun _ hr _ hA => H.balance hF hG (fun _ hq => hw _ (Icc_subset_Icc_left hr.1 hq))
      (hs.trans hr.1) hr.2 ht hT hA hb hd⟩
  intro r hr
  have hr' := Icc_subset_Icc hs hT hr
  exact H.order.mono fun _ ho => tilt_bd hb hd
    (nonneg (ho _ (Icc_subset_Icc hs ht hr)) (hF.data hr')) (eval_nn _ (hG.data hr').nn)

end Twin
end StableHeat.Growth
