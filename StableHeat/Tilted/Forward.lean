import StableHeat.Tilted.Heat

/-! Testing on an arbitrary event at the earlier time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


lemma Twin.score_span (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (hd : 0 < δ) (hf : Absorbs a t F) (hg : Absorbs a t G)
    (ho : ∀ r ∈ Icc s t, F r ≤ G r) (hC : 0 ≤ C)
    (hc : ∀ r ∈ Icc s t, ∀ y, G r y^(a-1)-F r y^(a-1) ≤ C) :
    (∫ ω in A, score δ 1 F G X Y t ω ∂P) ∈
      Icc (exp (-((t-s)*C))*(∫ ω in A, score δ 1 F G X Y s ω ∂P))
        (∫ ω in A, score δ 1 F G X Y s ω ∂P) := by
  let D : Ω × ℝ → ℝ := fun w => A.indicator (fun _ => 1) w.1
  have hb : Mode 1 := Or.inl rfl
  have J : Book H s t δ 1 F D (fun _ => 0) := by
    refine ⟨hs,hle,ht,hd,hb,hf,?_,ae_of_all _ fun ω _ _ =>
      indicator_nonneg (fun _ _ => zero_le_one) ω,ae_of_all _ fun _ => le_rfl⟩
    have h := Action.of_const P ℱ s t (measurable_const.indicator hA)
      (C := 1) (ae_of_all _ fun ω => show |A.indicator (fun _ => (1:ℝ)) ω| ≤ 1 by
        by_cases hw : ω ∈ A <;> simp [hw])
    simpa only [cost,no_cost,sub_zero] using! h
  have he (r) : (∫ ω in A, score δ 1 F G X Y r ω ∂P) = expected P D δ 1 F G X Y r := by
    rw [← integral_indicator (ℱ.le _ _ hA)]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      by_cases hw : ω ∈ A <;> simp [D,asset,payout,hw])
  rw [he s,he t]
  constructor
  · have hp : Payment a 1 s t F G (fun _ => C) := ⟨measurable_const,fun _ _ => hC,
      integrable_const _,fun v hv => ⟨C,hc v (Ioc_subset_Icc_self hv),by simp⟩⟩
    simpa only [discount,setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hle),
      smul_eq_mul,mul_zero,integral_zero,sub_zero] using
        J.test_bound hg ho hp (C := 0) (by simp)
  · have h := J.formula hg ho (φ := fun _ => 0) measurable_const
      (fun _ _ => le_rfl) (integrable_zero _ _ _)
    have hi := h.value
    simp only [discount,integral_zero,neg_zero,exp_zero,one_mul,zero_add,sub_zero] at hi
    rw [← sub_nonneg,← hi]
    apply integral_nonneg_of_ae
    filter_upwards [H.scene hs ht,clock_time P s t,clock_event J.nn s t] with w hw hr hn
    have hv := Ioc_subset_Icc_self hr
    have h₁ := hf.data ⟨hs.trans hv.1,hv.2⟩
    have h₂ := hg.data ⟨hs.trans hv.1,hv.2⟩
    exact mul_nonneg (mul_nonneg (hn _ hv) (tilt_pos _ hd (hw.nn h₁) _).le)
      (hw.premium_bound H.ha h₁ h₂ (ho _ hv) hb hd (hc _ hv)).2.1

def revFlow (a t : ℝ) (f : ℝ → ℝ) (r : ℝ) := functionV a f (t-r)

lemma rev_absorbs (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) (t) :
    Absorbs a t (revFlow a t f) :=
  ⟨(hf.mild ha).meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd),
    _,flow ha hf hc,fun _ _ => rfl⟩

def quote (a ε t : ℝ) (f : ℝ → ℝ) (X Y : Path Ω) (r : ℝ) (ω : Ω) :=
  score (ε^2) 1 (revFlow a t (fun _ => ε)) (revFlow a t (fun y => f y + ε)) X Y r ω / ε

lemma Twin.forward (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (he : 0 < ε) (hf : Data f) (hc : Continuous f)
    (hb : ∀ y, f y ≤ C) :
    (∫ ω in A, quote a ε t f X Y t ω ∂P) ∈
      Icc (exp (-((t-s)*(C+ε)^(a-1)))*(∫ ω in A, quote a ε t f X Y s ω ∂P))
        (∫ ω in A, quote a ε t f X Y s ω ∂P) := by
  have hd := constant_data he.le
  have hg := hf.add hd
  have hC := (hf.nn 0).trans (hb _)
  have hi := H.score_span hs hle ht hA (sq_pos_of_pos he)
    (rev_absorbs H.ha hd continuous_const t) (rev_absorbs H.ha hg (hc.add continuous_const) t)
    (fun r _ y => hd.ordered hg H.ha (fun y => le_add_of_nonneg_left (hf.nn y)) _ y)
    (C := (C+ε)^(a-1)) (by positivity) (fun r _ y =>
      (sub_le_self _ (rpow_nonneg ((hd.sol H.ha (t-r)).nn y) _)).trans
        (rpow_le_rpow ((hg.sol H.ha _).nn y)
          ((hg.le H.ha _ y).trans (heat_cap hg (fun y => add_le_add_left (hb y) ε) _ _))
          (sub_nonneg.mpr H.ha.1.le)))
  unfold quote
  rw [integral_div,integral_div,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hi.1 he.le,div_le_div_of_nonneg_right hi.2 he.le⟩

end StableHeat.Growth
