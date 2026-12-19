import checks.AllStopped
import checks.GapJump
import checks.CountableJumpsLemma

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def leftAmount (a d : ℝ) (μ ν : State) (w : World) (t : ℝ) :=
  leftLim (fun s => excess a d μ ν s w) t

def gapPower (a d : ℝ) (μ ν : State) (w : World) (t : ℝ) :=
  ∫ x, gapRoot a d μ ν t w x ^ a

lemma gap_power_meas (a d μ ν) :
    Measurable (uncurry (gapPower a d μ ν)) := by
  have hm (η) := mdensity (S := (World × ℝ) × ℝ) a d η measurable_fst.snd
    measurable_fst.fst measurable_snd
  have hh : Measurable (fun p : (World × ℝ) × ℝ => gapRoot a d μ ν p.1.2 p.1.1 p.2 ^ a) := by
    unfold gapRoot root
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

lemma left_amount_ae (T) :
    ∀ᵐ w ∂P₀, leftAmount a d μ ν w =ᵐ[Joint.spanTime T] fun t => Mₜ t w := by
  filter_upwards [H.right] with w hw
  have hc : ∀ᵐ t ∂volume, ContinuousAt (fun t => Mₜ (max t 0) w) t :=
    ae_iff.mpr ((Manuscript.Details.countable_right_jumps hw).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hc] with t ht hc'
  have h' : ContinuousAt (fun t => Mₜ t w) t := by
    refine hc'.congr ?_
    filter_upwards [le_mem_nhds ht.1] with s hs
    rw [max_eq_left hs]
  exact h'.continuousWithinAt.leftLim_eq

lemma gap_power_bound (h : Good a d μ ω) (t x) : gapRoot a d μ ν t ω x ^ a ∈
    Icc (0:ℝ) |density a d μ t ω x-density a d ν t ω x| := by
  have ha := zero_lt_one.trans H.ha.1
  have hp : 0 ≤ gapRoot a d μ ν t ω x := sub_nonneg.mpr
    (Jump.root_mono ha (density_nn ..) (h.ordered_density ha H.hd.le H.order ..))
  exact ⟨rpow_nonneg hp _,(congrArg (fun y => y ^ a) (abs_of_nonneg hp).symm).trans_le
    (Joint.root_gap H.ha.1 (density_nn ..) (density_nn ..))⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.gap_power_meas
#print axioms StableHeat.Cut.Concentration.left_amount_ae
#print axioms StableHeat.Cut.Concentration.gap_power_bound

