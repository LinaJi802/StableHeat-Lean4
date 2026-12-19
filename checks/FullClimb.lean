import checks.FromHeights

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

def pathFactor (β b δ D c d : ℝ) :=
  factorAt β b δ (crossingCost (commonCost b δ) D c d)

lemma pathFactor_pos (β b δ D c d) : 0 < pathFactor β b δ D c d := by
  unfold pathFactor factorAt
  positivity

theorem full_climb (q : Share H m₀) (hg : IntervalRule a R 4 b d)
    (hd : 0 < δ) (hδ : 6*δ ≤ 4-p a*log 2) (hβ : 7*δ ≤ (β-p a)*log 2)
    (hc : 0 < c) (hx : Pin μ η m₀ ξ) (hi : c*grid J^p a ≤ m₀)
    (hb : Likely Q₀ (2/50) (fun w => ∀ n ≤ J,
      ((exceptional X Y a ξ J n R w).card : ℝ) ≤ δ*n+D)) :
    Likely Q₀ (4/50) (LowerPath Mₜ J β (pathFactor β b δ D c d)) := by
  let _ := q.prob
  have hp : 0 < β := by
    have he : 0 < (β-p a) * log 2 := lt_of_lt_of_le (by positivity) hβ
    exact (zero_lt_one.trans (one_lt_p H.ha)).trans (sub_pos.mp
      (pos_of_mul_pos_left he (log_pos (by norm_num : (1:ℝ) < 2)).le))
  refine (((both_bounds q hg.bound hd J).and hb).weaken
    (by norm_num : (2:ℝ)/50+2/50 ≤ 4/50)).lift ?_
  filter_upwards [q.backed.uniform_positive,conditional_bounds q hx hg J,Share.ae q.cap0]
    with w hw hE h₀ hu
  have hm : ∀ i ≤ J, 0 < branchMass X Y J w i := by
    obtain ⟨z,hz,h⟩ := hw
    exact fun i he => hz.trans_le (h _ (epoch_mem he))
  have hc' : log c ≤ gammaAt a (branchMass X Y J w) J :=
    height_big hc (show c*grid J^p a ≤ branchMass X Y J w J by simpa [branchMass,h₀])
  have hU (k : ℕ) (hk : k ≤ J) :
      (∑ j ∈ Finset.range k, flagged X Y a ξ R J j w) ≤ δ*k+D :=
    (flagged_count X Y a ξ R J k w).trans_le (hu.2 k hk)
  refine from_heights hd hp hβ hw (fun i hi' => ?_) hu.1.2
  exact all_heights (b := b) hm hc' hE hU hu.1.1 (common_nonneg b hd) hd hδ hi'

end StableHeat.Restart

#print axioms StableHeat.Restart.pathFactor
#print axioms StableHeat.Restart.pathFactor_pos
#print axioms StableHeat.Restart.full_climb

