import checks.ChooseThreshold
import checks.OrdersByStopping
import checks.SingleRankConditional

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma choose_ranked (ha : 1 < a) (hβ : 0 < β) (hB : 2*β < B) (hz : 0 < z) (D : ℝ) :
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
  obtain ⟨K,hK,hk⟩ := (Concentration.threshold ha D).exists
  have hu : b < 1/8 := by nlinarith only [hb.error,hb.pos,hc]
  exact ⟨⟨β,z,K,C,δ,b,hβ,hz,hK,hh,hb⟩,rfl,rfl,hs,hc,hu,fun h => hk h⟩

theorem ranked_trials (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ B > 1, ∃ K > 0, ∃ C > 0, ∃ H D, Trials a μ B K C H D := by
  obtain ⟨B,β,δ,hB,hB',hβ,hβ',_,_⟩ := (packing_iff _ _).mpr hl
  have hp := zero_lt_one.trans (one_lt_p ha)
  obtain ⟨η,hη⟩ := (Randomized.growth_by_stopping ha hl hμ hB hB' hβ).exists
  obtain ⟨L,K,hK,C,hC,b,_,z,hz,D,_,hs⟩ := hη.exists
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := choose_ranked ha.1 (hp.trans hβ) (B := B) (by linarith only [hβ']) hz
    (major a (relax D))
  refine ⟨B,by linarith only [one_lt_p ha,hB],K,hK,C,hC,H,D,fun j hj => ?_⟩
  obtain ⟨U,hU,_,_,hj',hd⟩ := hs j
  refine ⟨U,hj',hU,?_⟩
  filter_upwards [hd] with d h
  refine ⟨⟨h.1,by omega,?_,by rwa [hU],h₃⟩,h.2.2.2.1⟩
  rw [h₁,h₂]
  exact h.2.2.2.2.2

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.choose_ranked
#print axioms StableHeat.Cut.Ranked.ranked_trials

