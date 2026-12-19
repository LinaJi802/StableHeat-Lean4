import checks.ObservedMoment

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Transfer of the tested mass bound from Y to X before the mass exit.
The extra upper bound on h is eventually automatic for fixed b. -/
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
local notation "P₃" => piSpeed X Y u u' a h C
local notation "U₃" => amount X a h δ b₀
local notation "V₃" => amount Y a h δ b₀
local notation "M₃" => piValue X Y a h (spatial a C) b₀
local notation "E₃" => Windows.kept Q₂ a b L₂ M b₀

lemma Live.amount_gap (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ))) (hd : 0 < δ)
    (ht : t ∈ Ico 0 (S₀).E) : U₃ t - V₃ t ≤ h := by
  have ht' := (hw.actual L.inRect.1
    ⟨ht.1,ht.2.le.trans (L.bounds (Z := Z) hw).2.2⟩).1.2
  have hr : h ≤ remaining h b₀ t := by
    unfold remaining oldTime
    linarith only [ht']
  have hr' := hw.step.1.trans_le hr
  have hh := L.below (Z := Z) hw ht
  have hj := gap_small hw.alpha hw.step.1 hr hh.1 hh.2 hz b₀.1.2
  have hn := Growth.nonneg hh.1 (infinite_data hw.alpha hr' b₀.1.2)
  refine le_trans (diff_bound hh.1 (zoom_data (broad_data hd) hr' a b₀.1.2).toBB ?_)
    ((le_add_of_nonneg_left hn).trans (hj.trans hs))
  intro y
  exact mul_le_of_le_one_right (rpow_nonneg hr'.le _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _)))

lemma Live.small_upper (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ))) (hd : 0 < δ)
    (ht : t ∈ Ico 0 (S₀).E) (hb : h ≤ log b/b) (hy : V₃ t ≤ 2*log b/b) :
    U₃ t ≤ 3*log b/b := by
  have hh := L.amount_gap hw hs hz hd ht
  rw [mul_div_assoc] at hy ⊢
  linarith only [hh,hb,hy]

lemma small_enough (hb : 1 < b) : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ log b/b :=
  (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
    (div_pos (log_pos hb) (zero_lt_one.trans hb)))).mono fun _ hh => le_of_lt hh

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.amount_gap
#print axioms StableHeat.Growth.Sampling.Live.small_upper
#print axioms StableHeat.Growth.Sampling.small_enough

