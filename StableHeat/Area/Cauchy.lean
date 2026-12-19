import StableHeat.Area.Separation

/-! Cauchy criterion for a positive real parameter tending to zero, and its failure for the masses A_d on every noise space. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Counting
variable [IsProbabilityMeasure P] {E : Type*} [PseudoMetricSpace E] {F : ℝ → Ω → E}

def CauchyInProbability (P : Measure Ω) (F : ℝ → Ω → E) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ d ∈ Ioo 0 r, ∀ e ∈ Ioo 0 r,
    P.real {w | ε < dist (F d w) (F e w)} < η

lemma cauchy_of_tendsto {g : Ω → E} (h : TendstoInMeasure P F (𝓝[>] (0:ℝ)) g) :
    CauchyInProbability P F := by
  intro ε hε η hη
  let A d := {w | ε/2 ≤ dist (F d w) (g w)}
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), P.real (A d) < η/2 :=
    (tendstoInMeasure_iff_measureReal_dist.mp h _ (half_pos hε)).eventually
      (gt_mem_nhds (half_pos hη))
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨r,hr,fun d hd e he => ?_⟩
  have ha : P.real (A d) < η/2 := hh hd
  have hb : P.real (A e) < η/2 := hh he
  refine lt_of_le_of_lt (measureReal_mono (s₂ := A d ∪ A e) ?_)
    ((measureReal_union_le _ _).trans_lt (by linarith))
  intro w hw
  change ε < dist _ _ at hw
  simp only [mem_union,A,mem_ofPred_eq]
  have hk := dist_triangle (F d w) (g w) (F e w)
  rw [dist_comm (g w)] at hk
  by_contra! h'
  linarith

omit [IsProbabilityMeasure P] in
lemma not_cauchy_of_gap {D E' : ℕ → ℝ}
    (hD : ∀ n, 0 < D n) (hE : ∀ n, 0 < E' n)
    (hd : Tendsto D atTop (𝓝 0)) (he : Tendsto E' atTop (𝓝 0))
    (hξ : 0 < ξ) (hg : ∀ n, ξ < P.real {w | ξ < dist (F (D n) w) (F (E' n) w)}) :
    ¬ CauchyInProbability P F := by
  intro h
  obtain ⟨r,hr,h⟩ := h ξ hξ ξ hξ
  obtain ⟨n,hn,hn'⟩ := ((hd.eventually (gt_mem_nhds hr)).and
    (he.eventually (gt_mem_nhds hr))).exists
  exact (hg n).not_ge (h _ ⟨hD n,hn⟩ _ ⟨hE n,hn'⟩).le

variable (R : Rain a P ℱ)

theorem mass_not_cauchy (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ¬ CauchyInProbability P (fun d => area (R.path d μ)) := by
  obtain ⟨ξ,hξ,D,E',hD,hE,hd,he,h⟩ := non_cauchy ha hl hμ
  refine not_cauchy_of_gap hD hE hd he hξ fun n => ?_
  simpa only [Real.dist_eq] using h R n

theorem mass_no_limit (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) (g : Ω → ℝ) :
    ¬ TendstoInMeasure P (fun d => area (R.path d μ)) (𝓝[>] (0:ℝ)) g :=
  fun h => mass_not_cauchy R ha hl hμ (cauchy_of_tendsto h)

end StableHeat.Area

