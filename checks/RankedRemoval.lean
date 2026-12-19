import checks.JointAtAcceptance

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

/-- Removing a specified point, including its time and size in the output. -/
def removeRank (a : ℝ) (j i : ℕ) (ω : World) : Mark × World :=
  (pick a j i ω,wipe (pick a j i ω).1 ω)

lemma removeRank_meas (a j i) : Measurable (removeRank a j i) :=
  (mpick ..).prodMk (mwipe (mpick ..).fst measurable_id')

theorem removeRank_law (ha : a ∈ Ioo (1:ℝ) 2) (j i) :
    MeasurePreserving (removeRank a j i) (arrivalLaw a j i)
      (((intensity a).prod (base a)).restrict {z | atRank a j i z.2 z.1}) := by
  refine ⟨removeRank_meas ..,Measure.ext fun D hD => ?_⟩
  let X := fun ω (p : Mark) => flag ((p,wipe p.1 ω) ∈ D)
  have hm : Measurable (uncurry X) :=
    mflag ((measurable_snd.prodMk (mwipe measurable_snd.fst measurable_fst)) hD)
  have hr := matRank a j i measurable_snd measurable_fst
  rw [Measure.map_apply (removeRank_meas ..) hD,Measure.restrict_apply' hr,inter_comm]
  refine (flag_integral (arrivalLaw a j i) (I := fun ω => removeRank a j i ω ∈ D)
    ((removeRank_meas ..) hD)).symm.trans ?_
  refine Eq.trans ?_ (flag_integral ((intensity a).prod (base a))
    (I := fun z : Mark × World => atRank a j i z.2 z.1 ∧ z ∈ D) (hr.inter hD))
  rw [lintegral_prod _ (mflag (I := fun z : Mark × World => atRank a j i z.2 z.1 ∧ z ∈ D) (hr.inter hD)).aemeasurable]
  refine (pick_integral ha j i hm).trans ?_
  refine lintegral_congr fun p => lintegral_congr_ae ?_
  filter_upwards [wipe_ae a p.1] with ω hw
  rw [show X (mark a ω p) p = flag ((p,ω) ∈ D) by
    dsimp only [X]; rw [wipe_current,hw],flag_and]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.removeRank_meas
#print axioms StableHeat.Selection.Randomized.removeRank_law

