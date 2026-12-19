import checks.LowerScale

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A bound on the whole average, including its time normalization. -/

lemma unit_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ → ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hm : AEMeasurable (Function.uncurry F) (P.prod (days l L)))
    (h : ∀ᵐ w ∂P, ∀ᵐ t ∂days l L, F w t ∈ Icc 0 1) :
    bracketMean P F l L ≤ 1 := by
  have hb := Budget.constant P (show 0 ≤ (days l L).real univ from ENNReal.toReal_nonneg)
  have he := hm.aestronglyMeasurable.prodMk_left
  obtain ⟨hi,hj⟩ := joint_int hm hb ((h.and he).mono fun _ hv => unit_budget hv.2.aemeasurable hv.1)
  rw [integral_prod_symm _ hi,probReal_univ,one_mul,days_size] at hj
  rw [bracketMean,div_le_iff₀ hl,one_mul]
  exact hj.trans (max_le (by linarith) hl.le)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

variable {B K : ℝ}
local notation "T₁" => finish X Y u u' a z h Z
local notation "Y₀" => yValue Y a h d
local notation "L₀" => lValue X Y a h C
local notation "J₀" => jValue X Y u u' a h
local notation "Y₁" => ySpeed X Y u u' a h d
local notation "L₁" => lSpeed X Y u u' a h C
local notation "W₁" => workRate X Y u u' a h d C
local notation "V₁" => costTime X Y u u' a z h d C Z
local notation "B₁" => cutHeight X Y a h
variable {ρ σ M : ℝ}
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "V₂" => days (ell h) L₂
local notation "Y₂" => Windows.paid Q₂ a b L₂ M
local notation "W₂" => Windows.spent Q₂ a ρ b (ell h) L₂ σ M

theorem finite_upper (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M) :
    bracketMean H₁ Y₂ (ell h) L₂ ≤ 1 := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have he := path_costs q hd hy hm hw hs hz ht hI hM hδ hb hr hcut
  obtain ⟨hi,_⟩ := window_meas (ρ := ρ) (σ := σ) (M := M) H hw ht.guard.le ht.spatial.positive.le
    hδ hb hM.time (h₀.mono fun _ h => h.1)
  exact unit_mean (by linarith only [hw.lower]) (period_pos hδ (log_gt_one hb).le).le hi
    (he.mono fun _ hv => (days_in _ _).mono fun _ hu => (hv.1 _ hu).2.2.paid)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.unit_mean
#print axioms StableHeat.Growth.Sampling.finite_upper

