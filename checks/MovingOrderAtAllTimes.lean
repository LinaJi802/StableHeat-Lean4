import checks.ClosedStripOrder
import checks.TimeSides

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

open Manuscript.Mesh
open scoped Restart.Space
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 600000 in
lemma order_on_strip (R : Run a μ D) (S : Run a ν D) (j : ℕ)
    (h : ∀ᵐ w ∂Q a, stripSequence S.field w j ≤ stripSequence R.field w j) :
    ∀ᵐ w ∂Q a, ∀ᵐ t ∂spanTime j, (S.state t w : Measure ℝ) ≤ R.state t w := by
  filter_upwards [h,R.field_int j,S.field_int j,
    Measure.ae_ae_of_ae_prod ((R.solution.segment j).slices le_rfl),
    Measure.ae_ae_of_ae_prod ((S.solution.segment j).slices le_rfl)] with w hw hu hv hx hy
  unfold stripSequence at hw
  have hle : panel S.field w ≤ᵐ[strip j] panel R.field w := by
    filter_upwards [pack_coe hv,pack_coe hu,(Lp.coeFn_le _ _).mpr hw] with z hz hg h'
    exact hz.ge.trans (h'.trans hg.le)
  filter_upwards [hx,hy,Measure.ae_ae_of_ae_prod hle] with t ht hs he
  rw [hs.rep,ht.rep]
  exact withDensity_mono (he.mono fun _ hp => ENNReal.ofReal_le_ofReal hp)

/-- Use the closed positive cone on each finite strip, then right continuity. -/
theorem moving_order (R : Run a μ D) (S : Run a ν D) {φ : ℕ → ℕ}
    (ho : ∀ n, (V n : Measure ℝ) ≤ U n)
    (hl : Tendsto (fun n => movingLaw a (D (φ n)) (U (φ n)) (V (φ n))) atTop
      (𝓝 (endLaw R S))) :
    ∀ᵐ w ∂Q a, ∀ t ≥ 0, (S.state t w : Measure ℝ) ≤ R.state t w := by
  filter_upwards [ae_all_iff.mpr (fun j : ℕ => order_on_strip R S j
    (strip_order_limit R S ho hl j))] with w hw t ht
  obtain ⟨j,hj⟩ := exists_nat_gt t
  have hh := rightAE_le ht hj
  have hk : rightAE t ≤ 𝓝[>] t := inf_le_left
  have he := closed_order (((S.pathwise w).isRightContinuous t).tendsto.mono_left hk)
    (((R.pathwise w).isRightContinuous t).tendsto.mono_left hk) (by
      filter_upwards [(hw j).filter_mono hh,hk self_mem_nhdsWithin] with s hs hs'
      rwa [max_eq_left (ht.trans (le_of_lt hs'))])
  rwa [max_eq_left ht] at he

theorem moving_twin (R : Run a μ D) (S : Run a ν D) {φ : ℕ → ℕ}
    (ho : ∀ n, (V n : Measure ℝ) ≤ U n)
    (hl : Tendsto (fun n => movingLaw a (D (φ n)) (U (φ n)) (V (φ n))) atTop
      (𝓝 (endLaw R S))) :
    Growth.Twin (rain a) μ ν R.state S.state R.field S.field :=
  ⟨R.ha,R.solution.segment 1,S.solution.segment 1,
    (moving_order R S ho hl).mono fun _ hw t ht => hw t ht.1⟩

end StableHeat.Joint

#print axioms StableHeat.Joint.order_on_strip
#print axioms StableHeat.Joint.moving_order
#print axioms StableHeat.Joint.moving_twin

