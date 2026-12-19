import checks.LaplaceMarkShift
import checks.RelativeCharge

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

variable [IsProbabilityMeasure P]

theorem Transit.ratio_law (hf : Transit T f (react a f)) (hg : Transit T g (react a g))
    (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    let R := tiltBy P (currentExp X f) T
    IsProbabilityMeasure R ∧ Balance N R T (laplaceRate a f ξ) ∧
    Martingale (fun i : Icc (0:ℝ) T => relativeNow X f g i.val) (Horizon.during ℱ T) R := by
  have q := hf.mark_shift H ha ht
  obtain ⟨_,hR,hc,h₁⟩ := normalize_laplace q.mart.trace ht (fun _ => exp_pos _)
  exact ⟨h₁,Balance.rescale q.tilted hc,quotient_martingale q.history q.mart.trace
    (hg.exp_free H ha ht) (fun _ _ _ => exp_pos _) hc⟩

theorem moving_martingale {b δ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 ≤ b) (hd : 0 < δ) (hT : 0 ≤ T) (ht : T < t)
    (H : Segment N η Y ξ' T) (x : ℝ) :
    let V := cone a t x
    let W := stream a t T x b δ
    let R := tiltBy P (currentExp Y V) T
    IsProbabilityMeasure R ∧ Balance N R T (laplaceRate a V ξ') ∧
    Martingale (fun i : Icc (0:ℝ) T => relativeNow Y V W i.val) (Horizon.during ℱ T) R := by
  have hf := cone_transit ha (sub_pos.mpr ht) T x
  rw [add_sub_cancel] at hf
  exact hf.ratio_law (stream_transit ha hb hd ht x) H ha hT

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.ratio_law
#print axioms StableHeat.Growth.Sampling.Quadratic.moving_martingale

