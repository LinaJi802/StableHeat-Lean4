import checks.CostByDensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Applying the density calculation on the active set. The a.e.
identities for the densities are transported to the logarithmic clock
only inside the interval on which they have been proved. -/
open Classical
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

theorem Live.price_by_density (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (ht : Tests a d c B C K) (hg : (S₀).Good (ell h) (bracketConstant a))
    (hd : 0 < δ) (hb : exp 1 < b) (hh : h ≤ log b/b)
    (hR : ∀ᵐ t ∂volume, t ∈ Ico 0 τ₁ →
      DensityResult a (testGap X Y a h b₀ t) (remaining h b₀ t) b₀.1.2 C δ
        (u (oldTime h b₀ t) b₀.2) (u' (oldTime h b₀ t) b₀.2)) :
    ∀ᵐ q ∂volume, q ∈ Ico 0 τ₁ → 0 < E₃ q →
      costConstant a * costScale a δ b ≤ 1 + J₀ q := by
  obtain ⟨ε,hε,hb'⟩ := L.separated_test (Z := Z) hw hz.1
  filter_upwards [L.observations hw ht.spatial.positive.le d,ae_reclock hw L.inRect.1 L.onPath.2,hR]
    with q ho hq hR hu he
  have hv : q ∈ Icc 0 (spanTime h b₀.1.1) := ⟨hu.1,hu.2.le.trans hg.horizon.2⟩
  have hw' : q ∈ Ico 0 (S₀).E := ⟨hu.1,hu.2.trans_le hg.law.gstops.1.2⟩
  have hD := hε.trans_le (hb' q hv).1
  obtain ⟨S,hS,_,hL⟩ := ho hv
  have hr := L.remaining_pos hw hv
  have hp := (ht.spatial.normalized S hw.alpha hr hS hD).1
  rw [L.event_eq hw hz.1 ht.spatial ((exp_pos _).trans hb) hv] at he
  split at he
  next hq' =>
    obtain ⟨_,_,_,hm,hy⟩ := hq'
    have hlow := L.small_upper hw hs hz.2 hd hw' hh hy
    have hm₁ := L.pi_one hw hz.1 ht.spatial hv
    rw [lValue] at hL
    have hx := (log_injOn_pos (zero_lt_one.trans_le hm₁) (zero_lt_one.trans_le hp) hL).symm
    have hX : bar a (remaining h b₀ q) b₀.1.2 (u (oldTime h b₀ q) b₀.2) (broad δ) ≤
        3*log b/b := ((hq hv).1.eval _).symm.trans_le hlow
    exact (hR hu).cost S hw.alpha hr hD hd (large_b hb)
      (hx.trans_le hm) (zero_lt_one.trans_le hp) hX
  exact (lt_irrefl _ he).elim

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.price_by_density

