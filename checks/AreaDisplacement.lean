import checks.RankedEvents
import StableHeat.Area.Track

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

def displacement (H : Target) := H.floor / 4
lemma displacement_pos (H : Target) : 0 < displacement H := div_pos H.floor_pos (by norm_num)

lemma interval_mass {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (1:ℝ) 3))
    (hn : ∀ t, 0 ≤ f t) (ht : s ∈ Icc (1:ℝ) 2)
    (hl : ∀ t ∈ Ioc (s+1/2) (s+3/4), x ≤ f t) :
    x/4 ≤ ∫ t in Ioc (1:ℝ) 3, f t := by
  have hs : Ioc (s+1/2) (s+3/4) ⊆ Ioc (1:ℝ) 3 :=
    Ioc_subset_Ioc (by linarith only [ht.1]) (by linarith only [ht.2])
  refine le_trans ?_ (setIntegral_mono_set hf (ae_of_all _ hn) (ae_of_all _ fun _ h => hs h))
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (by finiteness))
    (hf.mono_set hs) measurableSet_Ioc hl)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

/-- Integrate the signed mass difference over [1,3]. On the subinterval
of ages [1/2,3/4], the lower curve is at least z·(1/2)^β. -/
lemma area_branches (ha : 0 < a) (hd : 0 ≤ d) (hj : 2 ≤ j) (hp : eligible a j p)
    (h₁ : Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Good a d μ (mark a ω (loPoint a j p)))
    (he : recorded H j p.2.1 (curve a d μ j ω p)) :
    displacement H ≤ Area.cutoff a μ d (mark a ω (hiPoint a j p)) -
      Area.cutoff a μ d (mark a ω (loPoint a j p)) := by
  have ho := full_order ha hd hp h₁ h₂
  have hs := (recorded_iff (curve_regular ha hd (positive_time hp).le h₁ h₂) ho).mp he
  have hu := along_mass (X := state a d μ) (h₁.cadlag ha hd) zero_le_one 3
  have hl := along_mass (X := state a d μ) (h₂.cadlag ha hd) zero_le_one 3
  unfold Area.cutoff Area.area
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← integral_sub hu hl]
  refine interval_mass (hu.sub hl) ?_ (show p.1 ∈ Icc (1:ℝ) 2 from box_time hp.1) ?_
  · intro t
    have h := (ho (t-p.1)).nn
    rw [curve,add_sub_cancel] at h
    exact h
  intro t ht
  have hg : grid j ≤ 1/4 := (grid_anti hj).trans (by norm_num [grid])
  have hm := hs.1 (t-p.1) ⟨by linarith only [ht.1],by unfold horizon;linarith only [ht.2,hg]⟩
  rw [curve,add_sub_cancel] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith only [ht.1,grid_pos j]) H.hβ.le) H.hz.le) hm

lemma area_replace (ha : 0 < a) (hd : 0 ≤ d) (hj : 2 ≤ j) (hp : eligible a j p)
    (hr : mark a (wipe p.1 ω) p = ω) (hw : Good a d μ ω) (hv : Good a d μ (replaceOne a j ω p))
    (he : recorded H j p.2.1 (branches a d μ j ω p)) :
    displacement H ≤ |Area.cutoff a μ d (replaceOne a j ω p) - Area.cutoff a μ d ω| := by
  rcases (full_pair ha hp).2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hh : mark a (wipe p.1 ω) (hiPoint a j p) = ω :=
      (congrArg (mark a (wipe p.1 ω)) h₁).symm.trans hr
    have hl : mark a (wipe p.1 ω) (loPoint a j p) = replaceOne a j ω p :=
      (congrArg (mark a (wipe p.1 ω)) h₂).symm
    have hs := area_branches ha hd hj hp (ω := wipe p.1 ω)
      (by rwa [hh]) (by rwa [hl]) he
    rw [hh,hl] at hs
    rw [abs_sub_comm]
    exact hs.trans (le_abs_self _)
  have hl : mark a (wipe p.1 ω) (loPoint a j p) = ω :=
    (congrArg (mark a (wipe p.1 ω)) h₁).symm.trans hr
  have hh : mark a (wipe p.1 ω) (hiPoint a j p) = replaceOne a j ω p :=
    (congrArg (mark a (wipe p.1 ω)) h₂).symm
  have hs := area_branches ha hd hj hp (ω := wipe p.1 ω)
    (by rwa [hh]) (by rwa [hl]) he
  rw [hh,hl] at hs
  exact hs.trans (le_abs_self _)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.interval_mass
#print axioms StableHeat.Cut.Concentration.area_branches
#print axioms StableHeat.Cut.Concentration.area_replace

