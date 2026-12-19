import checks.AdjacentBands
import checks.HeatBandDirect

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def twoProb (P : Measure Ω) (U : Ω → ℝ) (b : ℝ) :=
  P.real (band U b) + P.real (band U (b/2))

omit [IsProbabilityMeasure P] in
lemma twoProb_le (hw : Windows P U s Q d C) (hb : b ∈ Ioc 0 s) :
    twoProb P U b ≤ C*s^Q*halfLogs s b d := by
  have hh := hw.small (b/2) ⟨half_pos hb.1,by linarith [hb.1,hb.2]⟩
  rw [show s/(b/2) = 2*s/b by ring] at hh
  rw [halfLogs,mul_add]
  exact add_le_add (hw.small b hb) hh

theorem small_windows (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc 0 (h^γ a), ∀ x,
    let U := Bands.heat X s h x
    let V := Bands.heat Y s h x
    P.real (band (amount X Y s h x) b) ≤ P.real (adjacentBand U b) + P.real (adjacentBand V b) ∧
    P.real (adjacentBand U b) + P.real (adjacentBand V b) = twoProb P U b + twoProb P V b ∧
    twoProb P U b + twoProb P V b ≤ C*h^Rr a*halfLogs (h^γ a) b (Dr a) ∧
    C*h^Rr a*halfLogs (h^γ a) b (Dr a) ≤
      C*(1+logCost (Dr a))*h^Rr a*(1+log (h^γ a/b))^Dr a := by
  obtain ⟨K,hK,hk⟩ := heat_windows_direct hx ha hτ
  obtain ⟨L,hL,hl⟩ := heat_windows_direct hy ha hτ
  refine ⟨K+L,add_pos hK hL,fun s hs h hh b hb x => ?_⟩
  dsimp only
  have hu := hk s hs h hh x
  have hv := hl s hs h hh x
  refine ⟨adjacent_cover (heat_nn _ _ hh _) (heat_nn _ _ hh _) P b,
    congrArg₂ (· + ·) (adjacent_prob hu.meas b) (adjacent_prob hv.meas b),
    (add_le_add (twoProb_le hu hb) (twoProb_le hv hb)).trans_eq ?_,?_⟩
  · rw [unit_power ha hh]
    ring
  exact (mul_le_mul_of_nonneg_left (halfLogs_le (Geometric.time_pos ha).le hb)
    (by positivity : 0 ≤ (K+L)*h^Rr a)).trans_eq (by ring)

theorem unit_and_log (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ) :
    (∀ r > 1, P.real (band R r) ≤ 1 ∧ 1 ≤ r^Qr a) ∧
    ∃ K > 0, ∀ z ≥ (1:ℝ), (1+log z)^Dr a ≤ K*z^(d/2) :=
  ⟨fun _ hr => ⟨measureReal_le_one,one_le_rpow hr.le (Q_pos ha).le⟩,
    log_power (Geometric.time_pos ha) (half_pos hd)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.twoProb_le
#print axioms Manuscript.Details.small_windows
#print axioms Manuscript.Details.unit_and_log

