import checks.PairCharge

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

def bothHit (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (c : Coins)
    (ω : World) (p q : Mark) :=
  flag (p.1 < q.1 ∧ hit U a d μ B K H c ω p ∧ hit U a d μ B K H c ω q)

def twice (a : ℝ) (p q : Mark) (A : Set World) (F : World → Mark → Mark → ℝ≥0∞) :=
  ∫⁻ ω, flag (ω ∈ A) * F (mark a (mark a ω p) q) p q ∂base a

def atCut (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (c : Coins) (p q : Mark) (A : Set World) :=
  ∫⁻ ω, flag (ω ∈ A ∧ together U a d μ B K c p q ω) *
    ENNReal.ofReal (net (stopped a d μ U.j p q ω)) ∂base a

def atEnd (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (c : Coins) (p q : Mark) (A : Set World) :=
  ∫⁻ ω, flag (ω ∈ A ∧ together U a d μ B K c p q ω) *
    ENNReal.ofReal (earned a d μ U.j (mark a (mark a ω p) q) p) ∂base a

variable {A : Set World} (hs : Setup a d μ B K H U) (hq : eligible a U.j q)
  (ht : p.1 < q.1) (h : ∀ᵐ ω ∂base a, TwoPaths a d μ U.j ω p q)
  (hA : MeasurableSet[flow a q.1] A)
include hs hq ht h hA

/-- Optional sampling tested on an arbitrary event in the second history,
including both acceptances. The first deadline is allowed to precede q. -/
theorem transfer_end (c : Coins) :
    atCut U a d μ B K c p q A = atEnd U a d μ B K c p q A := by
  let φ := fun z : TwoSeeds => fun w => ENNReal.ofReal (net (evolve a d z.1 (leftTime U.j p q) w))
  have hf : Measurable (uncurry φ) := mwalk_net _ _ _ measurable_fst.fst measurable_snd
  have hm : MeasurableSet[flow a q.1] {ω | ω ∈ A ∧ together U a d μ B K c p q ω} :=
    hA.inter (past_both _ _ _ _ _ _ _ ht.le)
  refine Eq.trans ?_ ((future_weighted (positive_time hq).le hm
    (observed_past a d μ U.j p q) hf).symm.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hw
    exact congrArg₂ (· * ·) rfl (mark_mean hs.ha hs.hd.1 hw.ordered (leftTime_nn ..)).symm
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hw
  rw [hw.terminal_at]
  rfl

lemma tested_joint (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hdist : grid i < sep p q) (hr' : r ≤ 2*grid i) :
    twice a p q A (bothHit U a d μ B K H c) ≤ fee H a U r * atCut U a d μ B K c p q A := by
  have hm : MeasurableSet[flow a q.1] {ω | ω ∈ A ∧ together U a d μ B K c p q ω} :=
    hA.inter (past_both _ _ _ _ _ _ _ ht.le)
  have he := future_weighted (positive_time hq).le hm (observed_past a d μ U.j p q)
    (mrequiredFlag H a d U.j p q i)
  refine le_trans (lintegral_mono_ae ?_) (he.trans_le ?_)
  · filter_upwards [h] with ω hw
    by_cases hb : ω ∈ A ∧ (p.1 < q.1 ∧ hit U a d μ B K H c (mark a (mark a ω p) q) p ∧
        hit U a d μ B K H c (mark a (mark a ω p) q) q)
    · obtain ⟨ha,_,hp,hq'⟩ := hb
      have hb' : ω ∈ A ∧ together U a d μ B K c p q ω := ⟨ha,hp.1,hq'.1⟩
      rw [bothHit,yes ha,yes ⟨ht,hp,hq'⟩,yes hb',one_mul,one_mul]
      exact (yes (hw.required hs.hj i hp hq')).symm.le
    rw [bothHit,← flag_and,no hb]
    exact zero_le
  rw [atCut,← lintegral_const_mul' _ _ (fee_finite H a U r)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hw
  by_cases hb : ω ∈ A ∧ together U a d μ B K c p q ω
  · rw [yes hb,one_mul,one_mul]
    exact hw.charge hs hc hb.2 hr hdist hr'
  rw [no hb,zero_mul,zero_mul,mul_zero]

/-- Equation (4.23) as a conditional integral inequality for every event
known at q, with arbitrary fixed selection uniforms in the unit interval. -/
theorem at_second (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) (hr : grid i ≤ sep p q) :
    twice a p q A (bothHit U a d μ B K H c) ≤
      fee H a U (grid i) * atCut U a d μ B K c p q A :=
  tested_joint hs hq ht h hA hc (grid_pos _) (i := i+1)
    (by rw [Mix.grid_succ];linarith only [grid_pos i,hr]) (by rw [Mix.grid_succ];linarith)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.transfer_end
#print axioms StableHeat.Cut.Concentration.tested_joint
#print axioms StableHeat.Cut.Concentration.at_second

