import checks.SeparationAlongCutoffs
import checks.AreaFatou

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


variable {D₀ : ℕ → ℝ} {Z : World → ℝ}

theorem no_limit_by_rows (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hd : ∀ n, 0 < D₀ n) (ht : Tendsto D₀ atTop (𝓝 0)) (Z : World → ℝ) :
    ¬TendstoInMeasure (base a) (fun n => Area.cutoff a μ (D₀ n)) atTop Z := by
  intro he
  obtain ⟨B,_,K,hK,C,hC,H,D,hs⟩ := ranked_trials ha hl hμ
  obtain ⟨ψ,hψ,hrows⟩ := ranked_extraction hs hd ht
  obtain ⟨ξ,hξ,h⟩ := separate_rows (d₀ := D₀ ∘ ψ) hrows ha hK hC
  have hi := (area_fatou ha hd he).1
  let V := hi.aestronglyMeasurable.mk Z
  have hv : Z =ᵐ[base a] V := hi.aestronglyMeasurable.ae_eq_mk
  have hp := h V hi.aestronglyMeasurable.measurable_mk (hi.congr hv)
  have hu := (tendstoInMeasure_iff_measureReal_dist.mp (he.congr_right hv) ξ hξ).eventually
    (gt_mem_nhds hξ)
  obtain ⟨n,h₁,h₂⟩ := (hp.and (hψ.tendsto_atTop.eventually hu)).exists
  refine (h₁.trans_le (measureReal_mono ?_)).not_ge h₂.le
  intro w hw
  change ξ ≤ dist (Area.cutoff a μ (D₀ (ψ n)) w) (V w)
  rw [Real.dist_eq]
  exact le_of_lt hw

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.no_limit_by_rows

