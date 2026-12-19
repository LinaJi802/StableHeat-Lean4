import checks.AdmissibleClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

lemma joint_path : ∀ᵐ p ∂Gᵇ, LikelihoodPath (ell h) (Sᵇ p).E (Z₀ p) := by
  have hu : Gᵇ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have ha {U : Ω → Prop} (hh : ∀ᵐ w ∂P, U w) : ∀ᵐ p ∂Gᵇ, U p.2 :=
    hu.ae_le (Measure.quasiMeasurePreserving_snd.ae hh)
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,sample_finite q hd hy hm hw hz,
    ha H.high.cadlag,ha H.low.cadlag,ha N.simple_marks,ha (synchronous H H.ha),
    ha (segment_off_atoms H.high zero_le_one),ha (segment_off_atoms H.low zero_le_one)]
    with p hp hfin hx hY hs hj ho hu'
  apply site_log_path (b := p.1) (w₀ := p.2) hw hp.inRect hx hY _ hs
    (fun r hr hn => ⟨ho _ hr hn,hu' _ hr hn⟩) hj _ z
  · obtain ⟨δ,hδ,hb⟩ := hp.separated
    refine ⟨δ*z,mul_pos hδ q.positive,fun r hr => ?_⟩
    refine (mul_le_mul_of_nonneg_right (hb _ hr).1 q.positive.le).trans_eq ?_
    rw [G,G,Laplace.score,Laplace.score,div_one,div_mul_cancel₀ _ q.positive.ne']
  · have hM := corr_mark (earlyB_meas H h p.1.1 p.1.2) (halfTime h p.1)
    exact ⟨hM.meas.comp (measurable_const.prodMk measurable_id'),fun _ => corr_nonneg _ _ _,hfin⟩

omit q hd hy hm hw hz in
lemma joint_log_meas (H : Twin N μ η X Y ξ ξ') (hw : Wide a h) (z v) :
    AEMeasurable (fun p => Z₀ p v) (jointLaw P X Y μ η a z h) :=
  (second_measurable H hw v).mono_ac (withDensity_absolutelyContinuous _ _)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.joint_path
#print axioms StableHeat.Growth.Sampling.Quadratic.joint_log_meas

