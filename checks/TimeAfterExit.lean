import checks.ExitFirstInequality

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


namespace AtExit
open Laplace
variable {τ : Ω → ℝ} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "R₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

local notation "K₀" => exp (√(ell h)) * z
local notation "σ₁" => clipped (capital X Y) (exp (√(ell h))*z)
local notation "A₁" => reached (capital X Y) (exp (√(ell h))*z)


def rest (a h s : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioc s 1,
  ENNReal.ofReal ((t+h-s)^(-γ a-1/4))

lemma rest_meas (a h : ℝ) : Measurable (rest a h) := by
  let F : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | q.2 ∈ Ioc q.1 1}.indicator fun q =>
      ENNReal.ofReal ((q.2+h-q.1)^(-γ a-1/4))
  have hm : Measurable F := Measurable.indicator (by fun_prop)
    ((measurableSet_lt measurable_fst measurable_snd).inter (measurable_snd measurableSet_Iic))
  have e : rest a h = fun s => ∫⁻ t, F (s,t) := by
    funext s
    rw [rest,← lintegral_indicator measurableSet_Ioc]; rfl
  rw [e]
  exact hm.lintegral_prod_right'

lemma all_times (hd : -(39/40) ≤ d) (t : ℝ) : Budget volume (kernel d t) 40 := by
  have h : -1 < d := by linarith
  have hi := intervalIntegral.integral_comp_sub_right (a := t) (b := t+1) (fun x => x^d) t
  rw [sub_self,add_sub_cancel_left,integral_rpow (.inl h),rpow_def_of_pos zero_lt_one,log_one,
    zero_mul,exp_zero,zero_rpow (by linarith : d+1 ≠ 0),sub_zero,
    intervalIntegral.integral_of_le (by linarith)] at hi
  have he : (∫ q, kernel d t q) = 1/(d+1) := by
    have hh : kernel d t = (Ioc t (t+1)).indicator (fun q => (q-t)^d) := by
      ext q
      simp only [kernel,indicator,mem_Ioc]
      simp only [sub_pos,sub_le_iff_le_add',add_comm t (1:ℝ)]
    rw [hh,integral_indicator measurableSet_Ioc,hi]
  have hb : Budget volume (kernel d t) 40 := by
    have hp : 0 < d+1 := by linarith
    refine ⟨ae_of_all _ fun q => ?_,?_,he.trans_le ((div_le_iff₀ hp).mpr (by linarith))⟩
    · change 0 ≤ kernel d t q
      unfold kernel; split
      · next hh => exact rpow_nonneg hh.1.le _
      · exact le_rfl
    · by_contra hu
      rw [integral_undef hu] at he
      exact (show 0 < 1/(d+1) by positivity).ne he
  exact hb


lemma rest_bound (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hh : 0 < h) (hs : 0 ≤ s) : rest a h s ≤ 40 := by
  have hd : -(39/40) ≤ -γ a-1/4 := by unfold γ; linarith
  have hu := (all_times hd s).cap
  rw [ENNReal.ofReal_ofNat] at hu
  refine le_trans ?_ hu
  rw [rest,← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Ioc s (1:ℝ)
  · have h₀ := sub_pos.mpr ht.1
    have h₁ : t-s ∈ Ioc (0:ℝ) 1 := ⟨h₀,by linarith [ht.2]⟩
    rw [indicator_of_mem ht,Growth.kernel,ite_eq_left h₁]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos h₀
      (by linarith : t-s ≤ t+h-s) (by linarith [gamma_pos ha]))
  rw [indicator_of_notMem ht]
  exact bot_le

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.rest_meas
#print axioms StableHeat.Growth.Sampling.AtExit.all_times
#print axioms StableHeat.Growth.Sampling.AtExit.rest_bound

