import checks.RevealedDecision
import checks.FutureAtOffer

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

/-- Information at an accepted point. This keeps the original size, the entire
noise through that time, the revealed uniforms, the state just before the
point, and the larger and smaller starting states. -/
abbrev Snapshot := Mark × Measure Mark × Coins × State × States

def takeSnapshot (U : Rule) (a d : ℝ) (μ : State) (i : ℕ)
    (ω : World) (u : Coins) (p : Mark) : Snapshot :=
  (p,pastNoise ω p,prefixCoins i u,Cut.state a d μ p.1 (wipe p.1 ω),
    Selection.seed a d μ U.j (wipe p.1 ω) p)

lemma takeSnapshot_meas {E : Type*} [MeasurableSpace E] {w : E → World} {g : E → Coins}
    {P : E → Mark} (U a d μ i) (hw : Measurable w) (hg : Measurable g) (hp : Measurable P) :
    Measurable fun x => takeSnapshot U a d μ i (w x) (g x) (P x) :=
  hp.prodMk ((pastNoise_meas hw hp).prodMk (((prefixCoins_meas _).comp hg).prodMk
    ((Cut.mstate _ _ _ hp.fst (mwipe hp.fst hw)).prodMk
      (mseeds _ _ _ _ (mwipe hp.fst hw) hp))))

lemma takeSnapshot_past (U a d μ i u p) :
    Measurable[flow a p.1] (fun ω => takeSnapshot U a d μ i ω u p) := by
  have hp : Measurable[flow a p.1] (fun ω => pastNoise ω p) :=
    past_map (pastNoise_meas measurable_id' measurable_const)
      (fun ω _ ht => pastNoise_unchanged _ _ ht)
  have hm : Measurable[flow a p.1,flow a p.1] (wipe p.1) := by
    intro A ha
    refine ⟨(mwipe measurable_const measurable_id') ha.1,fun ω q ht => ?_⟩
    rw [mem_preimage,mem_preimage,wipe_insert,ite_eq_right ht.ne']
    exact ha.2 _ _ ht
  have hs : Measurable[flow a p.1] (fun ω => Cut.state a d μ p.1 ω) :=
    past_map (Cut.mstate _ _ _ measurable_const measurable_id')
      (fun ω q ht => Cut.state_before _ _ _ _ _ _ ht)
  exact measurable_const.prodMk (hp.prodMk (measurable_const.prodMk
    ((hs.comp hm).prodMk ((seed_past ..).comp hm))))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.takeSnapshot_meas
#print axioms StableHeat.Selection.Randomized.takeSnapshot_past

