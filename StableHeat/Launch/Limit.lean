import StableHeat.Launch.Final

/-! Strict exponential separation after removal of the discount. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


lemma tick_limit : Tendsto tick atTop atTop := by
  unfold tick
  simpa only [div_eq_inv_mul,id] using
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < (1000000:ℝ)⁻¹)

lemma loss_limit (a : ℝ) :
    Tendsto (fun n : ℝ => exp (1+878*tick n)*(54*exp (-n/200)+2*expense a n)*upperSize a)
      atTop (𝓝 0) := by
  have h₁ := (vanishes (by norm_num : (-4122:ℝ) < 0)).comp tick_limit
  have h₂ := (vanishes (by norm_num : (-13:ℝ) < 0)).comp tick_limit
  have h₃ := (vanishes_mul (by norm_num : (-13:ℝ) < 0)).comp tick_limit
  have h₄ := (((h₁.const_mul 54).add (h₂.const_mul 8)).add
    (h₃.const_mul (4000000*tax a*exp 1))).const_mul (exp 1*upperSize a)
  simp only [mul_zero,add_zero,Function.comp_def] at h₄
  refine h₄.congr' (.of_forall fun n => ?_)
  dsimp only [expense,saving]
  rw [exp_add 1 (878*tick n),show -4122*tick n = 878*tick n + -n/200 by unfold tick; ring,
    exp_add,show -13*tick n = 878*tick n + -891*tick n by ring,exp_add]
  unfold tick; ring

structure Tuning (a R D n : ℝ) : Prop where
  roof : Roof a D
  early : Timely a n
  reach : ∃ Q : Mix.Model a, ∃ R', Reach Q R' n
  start : exp (-n/100) ≤ savingSeed a R D
  strict : (54*exp (-n/200)+2*expense a n)*upperSize a <
      exp (-(1+878*tick n))*savingSeed a R D

lemma tuning (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < R) (hd : Roof a D) :
    ∀ᶠ n : ℝ in atTop, Tuning a R D n := by
  obtain ⟨Q⟩ := Mix.model ha
  obtain ⟨R',hR'⟩ := radius ha
  have hu := savingSeed_pos ha hr D
  filter_upwards [far_free ha,reaches Q hR',
    (vanishes (by norm_num : (-(1/100):ℝ) < 0)).eventually (gt_mem_nhds hu),
    (loss_limit a).eventually (gt_mem_nhds hu)] with n he hv h₁ h₂
  refine ⟨hd,he,⟨Q,R',hv⟩,?_,?_⟩
  · rw [show -n/100 = -(1/100)*n by ring]; exact le_of_lt h₁
  · rw [exp_neg,inv_mul_eq_div,lt_div_iff₀ (exp_pos _),mul_comm _ (exp _),← mul_assoc]
    exact h₂

lemma Attempt.impossible (U : Attempt H R S h ξ z I C n T x D K) (ht : Tuning a R D n) : False := by
  obtain ⟨Q,R',hq⟩ := ht.reach
  exact ht.strict.not_ge (U.necessary ht.roof hq ht.early ht.start)

end StableHeat.Growth
