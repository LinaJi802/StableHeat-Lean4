import checks.TransferUniformPath
import checks.MovingOrderAtAllTimes
import checks.ClosedCenteredTests

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p
def WindowGain (a β k L C c z : ℝ) : Prop :=
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
        {J : ℕ} {ξ m₀ : ℝ} {H : Twin N μ η X Y u v},
        Share H m₀ → Pin μ η m₀ ξ → c*grid J^p₀ a ≤ m₀ →
        (∀ n ≤ J, Mix.ledger a L ξ n η ≤ k*n+C) →
        IsProbabilityMeasure (shifted P X Y m₀) ∧
        9/10 ≤ (shifted P X Y m₀).real
          {ω | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*z*(grid J+t)^β ≤ capital X Y t ω}

set_option maxHeartbeats 800000 in
lemma uniform_path (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 < c)
    (hz : 0 < z) (hβ : 0 < β) (hg : WindowGain a β k L C c z)
    (j : ℕ) {K : Set State} (hK : IsCompact K) (B : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ ν ∈ K, ∀ x ∈ Icc (-B) B, ∀ m ∈ Icc (c*grid j^StableHeat.p a) B,
      (∀ i ≤ j, Mix.ledger a L x i ν ≤ k*i+C) →
      Likely (biased a d (place ν x m) ν m) (1/5) (LowerPath (excess a d (place ν x m) ν) j β z) := by
  by_contra hh
  obtain ⟨D,_,hD,hbad⟩ := failing_cutoffs (not_eventually.mp hh)
  have hd (n) : 0 < D n := (hbad n).2
  have hn n := (hbad n).1
  push Not at hn
  choose v hv u hu w hw hl hs using hn
  obtain ⟨ν₀,x,m,hxm,ι,hι,hx,hw',hy,hx'⟩ := centered_subseq hK hv hu hw
  let ν := recenter (-x) ν₀
  have hv'' : Tendsto (v ∘ ι) atTop (𝓝 ν) := undo_limit hy hx
  have ht : Tendsto (D ∘ ι) atTop (𝓝 0) :=
    (tendsto_nhds_of_tendsto_nhdsWithin hD).comp hι.tendsto_atTop
  have hu' : Tendsto (fun n => place (v (ι n)) (u (ι n)) (w (ι n))) atTop (𝓝 (place ν x m)) :=
    undo_pair hx' hx
  have hp := mul_pos hc (rpow_pos_of_pos (grid_pos j) (StableHeat.p a))
  have hpos : 0 < m := hp.trans_le hxm.2.1
  let R := Joint.Run.build ha (place ν x m) (d := D ∘ ι) (fun _ => hd _) ht
  let S := Joint.Run.build ha ν (d := D ∘ ι) (fun _ => hd _) ht
  obtain ⟨σ,hσ,hjoint,htrack⟩ := WindowLimit.moving_path R S hu' hv''
  let H := Joint.moving_twin R S (φ := σ)
    (U := fun n => place (v (ι n)) (u (ι n)) (w (ι n))) (V := v ∘ ι)
    (fun n => place_le _ _ _) hjoint
  have hpin := pin_place ν x hpos.le
  have q : Share H m := ⟨hpos,hpin.mass_eq⟩
  have hgr := hg q hpin hxm.2.1 (closed_centered_tests hL hy hl x)
  obtain ⟨n,h⟩ := ShortDip.transfer (R := R) (S := S) (φ := σ)
    (μ₀ := fun n => place (v (ι n)) (u (ι n)) (w (ι n))) (ν₀ := v ∘ ι) (w₀ := w ∘ ι) q (fun n =>
    couple_place ha (hd (ι n)) _ _ (hp.trans_le (hw (ι n)).1))
    hσ htrack hw' hc (fun n => (hw (ι n)).1) hβ hz hgr.2
  exact hs (ι n) h

end StableHeat.Cut

#print axioms StableHeat.Cut.uniform_path

