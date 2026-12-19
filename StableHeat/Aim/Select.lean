import StableHeat.Aim.Pole

/-! Uniform estimates up to and after each possible switching time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


lemma focus_of_point (S ξ) (hh : 0 < h) (hr : r ∈ Ioc (1/2:ℝ) 1)
    (hy : y ∈ Ioc (-1:ℝ) 1) : Focus S h ξ (S+h*r) (ξ+√h*y) := by
  refine ⟨by nlinarith [hr.1],by nlinarith [hr.2],?_⟩
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_le.mpr ⟨hy.1.le,hy.2⟩)

omit m in
lemma portion_le (hh : 0 < h) (hd : 0 < δ) (ha : a ∈ Ioo (1:ℝ) 2)
    (w : Ω × ℝ) (hw : Scene (u w.2 w.1) (u' w.2 w.1))
    (hb : 0 ≤ drain I S K w) (hy : S+h*r = T) (hx : ξ+√h*y = x)
    (hr : (T-w.2)/h ∈ Ioc (0:ℝ) 1) (he : (T-w.2)/h ≤ D) :
    holding (baseWeight I S K) δ 1 (cone a T x) (cone a T x) u u' w * K w ≤
      D^(9/25:ℝ) * portion a δ S h ξ u u' (drain I S K) (w,r,y) := by
  have hp := hr.1
  have ht := (div_pos_iff_of_pos_right hh).mp hp
  have hf := infinite_data ha ht x
  have hz := hw.nn hf
  have hu : r-(w.2-S)/h = (T-w.2)/h := by rw [← hy]; field_simp; ring
  have hj : h*((T-w.2)/h) = T-w.2 := by field_simp
  simp only [holding,current,cone,portion,aim,hu,hr,ite_true,hj,hx]
  rw [mul_right_comm,show baseWeight I S K w * K w = drain I S K w from mul_assoc _ _ _,
    mul_left_comm (D^_)]
  apply mul_le_mul_of_nonneg_left _ hb
  refine (tilt_one hd hz (hw.low.pair_nn hf.nn)).trans ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (add_nonneg hd.le hz)
  rw [rpow_neg hp.le,← div_eq_mul_inv]
  exact (one_le_div (rpow_pos_of_pos hp _)).mpr (rpow_le_rpow hp.le he (by norm_num))

lemma Twin.select (H : Twin N μ η X Y u u') (hl : 19/10 ≤ a) (hc : Envelope a C)
    (hh : 0 < h) (hd : 0 < δ) (hs : 0 ≤ S) (ht : S+h ≤ 1)
    (hp : Stake P ℱ S I) (hM : 0 ≤ M)
    (k : Meter P ℱ S (S+h) (gate (2*M) n u u'))
    (hw : (2*δ+C*h^(-p a)*(2*win P I X Y (S+h) M))*40 < ε) (ξ : ℝ) :
    ∃ T x, Focus S h ξ T x ∧ Selected P a δ S h ε T x I (gate (2*M) n u u') u u' := by
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hb⟩ := H.choose hl hc hh hd hs ht hp hM k hw ξ
  have hf := focus_of_point S ξ hh hr hy
  refine ⟨_,_,hf,⟨?_⟩⟩
  intro s t hs' hst ht' D hD he
  have hu := ht'.le.trans hf.upper
  have hj := k.base H hp hs hs' hst hu ht ht' hd (ξ+√h*y)
  have ha := (hb.smaller (clock_sub P hs' hu)).scale (rpow_nonneg hD.le (9/25:ℝ))
  refine ⟨hj.budget.nn,hj.budget.int,(integral_mono_ae hj.budget.int ha.int ?_).trans ha.le⟩
  filter_upwards [clock_time P s t,H.scene hj.hs hj.ht,ae_mono (clock_sub P hs' hu)
    (k.drain_nn hp)] with w hw hg hk
  exact portion_le hh hd H.ha w hg hk rfl rfl ⟨div_pos
    (sub_pos.mpr (hw.2.trans_lt ht')) hh,(div_le_one hh).mpr
    (by linarith only [hf.upper,hs',hw.1])⟩ (he _ hw)

end StableHeat.Growth
