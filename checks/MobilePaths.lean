import checks.MobileDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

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
local notation "E₀" => Ioc (0:ℝ) (LogSample.E S₀)

theorem Live.relative_read (W : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hb : 0 ≤ b) (hd : 0 < δ) (hp : Detected X Y u u' a h b₀ (S₀).E) (q : ℝ) :
    AEStronglyMeasurable (H₂ q) (volume.restrict (E₀)) ∧
    AEStronglyMeasurable (H₃ q) (volume.restrict (E₀)) := by
  obtain ⟨D',U,hU⟩ := hp
  have U' : Sensors a D' (remaining h b₀) (fun _ => b₀.1.2) (fun _ => 8/9)
      (fun t => u (oldTime h b₀ t) b₀.2) (fun t => u' (oldTime h b₀ t) b₀.2) :=
    { U with coefficient := measurable_const }
  have hm := moving_meas hw.alpha hb hd U.time U.point
    (show Measurable (fun t : ℝ => q-t) by fun_prop)
  have h₁ := hvalue_meas U.pole hm U.low
  have h₂ := U'.hdrift_read hm
  refine ⟨h₁.aestronglyMeasurable.congr ?_,h₂.aestronglyMeasurable.congr ?_⟩
  · filter_upwards [ae_restrict_of_ae (ae_reclock hw W.inRect.1 W.onPath.2),
      ae_restrict_mem measurableSet_Ioc] with t hr ht
    have hv := (hr ⟨ht.1.le,ht.2.trans (W.bounds (Z := Z) hw).2.2⟩).2
    dsimp only [hValue,laplaceValue,quotientValue,oldTime]
    rw [hv.eval,hv.eval]
  · filter_upwards [hU] with t ht
    dsimp only [laplaceSpeed]
    rw [ht]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.relative_read

