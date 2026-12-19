import checks.SuccessProbability
import StableHeat.Randomized.Envelope

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

/-- A single choice of the constants for all scales and all admissible
starting states of net mass at most D. -/
structure Uniform (a D : ℝ) (H : Target) : Prop where
  size : 64 ≤ H.C
  short : H.b < 1/8
  tail : ∀ {d : ℝ} {μ ν : State} {m t : ℝ}, Couple a d μ ν m → m ≤ D →
    t ∈ Icc (0:ℝ) 1 → Likely (biased a d μ ν m) (1/10) (fun w => excess a d μ ν t w ≤ H.K)

lemma choose (ha : 1 < a) (hβ : 0 < β) (hB : 2*β < B) (hz : 0 < z) (D : ℝ) :
    ∃ H : Target, H.β = β ∧ H.z = z ∧ H.power < B ∧ Uniform a D H := by
  obtain ⟨L,hL,hl⟩ := lenses
  let C := max L 64
  have hc : 64 ≤ C := le_max_right _ _
  have hC : 0 < C := hL.trans_le (le_max_left ..)
  have hh : Lenses C := by
    intro r hr x
    have h := hl r hr x
    exact ⟨h.reg,h.nn,h.le,fun y => (h.curvature y).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩
  let δ := (B-2*β)/(2*β)
  have hd : 0 < δ := div_pos (sub_pos.mpr hB) (by positivity)
  have hs : (2+δ)*β < B := by
    have he : δ * (2*β) = B-2*β := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hB]
  obtain ⟨b,hb⟩ := timing hC hd
  obtain ⟨K,hK,hk⟩ := tilted_tail ha D
  have hu : b < 1/8 := by nlinarith only [hb.error,hb.pos,hc]
  exact ⟨⟨β,z,K,C,δ,b,hβ,hz,hK,hh,hb⟩,rfl,rfl,hs,hc,hu,fun h => hk h⟩

open Selection Selection.Randomized

/-- The conditional kernel bound holds for every accepted history, with all
selection uniforms fixed and the common future sampled from the canonical law. -/
theorem accepted_single {U : Rule} {coins : Coins} {p : Mark}
    (hu : ∀ i, coins i ∈ Ioo (0:ℝ) 1) (hj : 1 ≤ U.j)
    (hs : Conditions a d B K U) (he : Envelope a d μ B K H.β H.z U)
    (ht : Uniform a (major a (relax U.H)) H)
    (hp : accepted U a d μ B K w coins p) :
    let θ := Selection.seed a d μ U.j (wipe p.1 w) p
    let m := U.massAt a d μ w p
    let E := success H U.j a d p.2.1 θ
    3/5 ≤ (biased a d θ.1 θ.2 m).real E ∧
    (base a).real E ∈ Icc (3/(5*H.K)*m) (1/H.z*m) := by
  obtain ⟨G,hpin,_,hl,_⟩ := he w coins hu p hp
  have hm := (hs.gain hu hp).2.2.trans
    (mul_le_of_le_one_right (major_pos ..).le (weight_le hs.ha _))
  exact single G hpin ht.size hj hl (ht.tail G hm (horizon_mem _))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.choose
#print axioms StableHeat.Cut.Concentration.accepted_single

