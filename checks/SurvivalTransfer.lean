import checks.NormalizeLoss

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)
open WindowLimit (limitChance open_lower limit_windows cutChance_mem)
variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

def survive (a d μ ν m T f) :=
  (biased a d μ ν m).real {w | above (excess a d μ ν) T f w}

lemma survive_mem (H : Couple a d μ ν m) (T f) : survive a d μ ν m T f ∈ Icc (0:ℝ) 1 := by
  let _ := H.prob
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem survival (W : Couple a d μ ν m) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) (ε/2)) (hc : 0 < c) (hb : c*ε^p₀ a ≤ m)
    (hm : MonotoneOn f (Icc 0 (1-ε))) (hf : Continuous f) :
    let u := cutChance a d μ ν m (1-ε) r f
    u - penalty a c ε r ≤ u - loss a m r ∧
    u - loss a m r ≤ survive a d μ ν m (1-ε) f ∧
    Likely (biased a d μ ν m) (1-u+penalty a c ε r) (above (excess a d μ ν) (1-ε) f) := by
  obtain ⟨hl,hk⟩ := loss_bound W (sub_nonneg.mpr hε.2) hr.1 (by linarith [hr.2,hε.1]) hm hf
  have hh := penalty_bound W.ha.1 hε.1 hc hr.1.le hb
  exact ⟨sub_le_sub_left hh _,hl,le_trans hk (add_le_add_right hh _)⟩

lemma subtract_liminf {u v : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hv : ∀ n, v n ∈ Icc (0:ℝ) 1)
    (hx : x ≤ liminf u atTop) (h : ∀ n, u n-y ≤ v n) :
    x-y ≤ liminf v atTop := by
  have hl := isBoundedUnder_of_eventually_ge (f := atTop)
    (u := u) (Eventually.of_forall fun n => (hu n).1)
  have hb := isBoundedUnder_of_eventually_ge (f := atTop)
    (u := v) (Eventually.of_forall fun n => (hv n).1)
  have hc := isBoundedUnder_of_eventually_le (f := atTop)
    (u := v) (Eventually.of_forall fun n => (hv n).2)
  refine (le_liminf_iff hc.isCoboundedUnder_ge hb).mpr fun z hz => ?_
  filter_upwards [eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (show z+y < x by linarith) hx) hl] with n hn
  linarith [h n]

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.survive_mem
#print axioms StableHeat.Cut.ShortDip.survival
#print axioms StableHeat.Cut.ShortDip.subtract_liminf

