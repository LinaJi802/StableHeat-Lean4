import checks.MovingQuotient

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Application of (4.15) before ω. Almost every time in the
localized interval represents a spatial density for both solutions. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {B K : ℝ}
local notation "Y₀" => yValue Y a h d b₀
local notation "L₀" => lValue X Y a h C b₀
local notation "J₀" => jValue X Y u u' a h b₀
local notation "Y₁" => ySpeed X Y u u' a h d b₀
local notation "L₁" => lSpeed X Y u u' a h C b₀

variable {ρ σ M q : ℝ}
local notation "H₂" => laplaceValue Y a b δ h b₀
local notation "H₃" => laplaceSpeed X Y u u' a b δ h b₀
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b

lemma log_gt_one (hb : exp 1 < b) : 1 < log b :=
  (lt_log_iff_exp_lt ((exp_pos _).trans hb)).mpr hb

lemma large_b (hb : exp 1 < b) : 1 < b := (one_lt_exp_iff.mpr zero_lt_one).trans hb

lemma Live.relative (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hd : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ)
    (hq : q ∈ Ioo (ell h/2+L₂) (ell h-1))
    (hm : WindowControl (ell h) τ₁ c B K Y₀ L₀ J₀ Y₁ L₁) :
    RelativeBounds a ρ b (ell h) L₂ τ₁ q J₀ (H₂ q) (H₃ q) := by
  have ho : q ≤ spanTime h b₀.1.1 := hq.2.le.trans (hw.span L.inRect.1).1
  have hs : Icc (q-L₂) (min q τ₁) ⊆ Icc (0:ℝ) (spanTime h b₀.1.1) :=
    Icc_subset_Icc (by linarith [hq.1,hw.lower]) ((min_le_left _ _).trans ho)
  have hp := (exp_pos _).trans hb
  refine ⟨hm.cost_int,hm.cost_nn,fun v hv =>
    quotient_range hw.alpha hd hp (sub_nonneg.mpr (hv.2.trans (min_le_left _ _)))
      (L.remaining_pos hw (hs hv)) _ _,?_⟩
  obtain ⟨ε,hε,hg⟩ := L.separated_test (Z := Z) hw hz
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [L.onPath.zoom hw L.inRect.1,ae_reclock hw L.inRect.1 L.onPath.2]
    with v hv h' ht
  have h₀ := hs (Ioc_subset_Icc_self ht)
  obtain ⟨S,hS⟩ := hv h₀
  have hY := (h' h₀).2
  have hr' := L.remaining_pos hw h₀
  have he : testGap X Y a h b₀ v =
      spread (infiniteTest a (remaining h b₀ v) b₀.1.2)
        (u (oldTime h b₀ v) b₀.2) (u' (oldTime h b₀ v) b₀.2) := hS _
  have hg' := hr.drift b hb (q-v) (sub_nonneg.mpr (ht.2.trans (min_le_left _ _)))
    _ hr' b₀.1.2 _ _ S ((hε.trans_le (hg _ h₀).1).trans_eq he)
  dsimp only [laplaceValue,laplaceSpeed,quotientValue]
  rw [he]
  unfold oldTime
  rw [hY.eval,hY.eval]
  exact hg'

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.large_b
#print axioms StableHeat.Growth.Sampling.Live.relative

