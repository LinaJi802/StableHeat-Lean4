import checks.SelectedCostBound

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


variable {F : World → Coins → Mark → Prop}

abbrev Record := ℝ≥0∞ × Mark × Measure Mark × Coins

def pastNoise (ω : World) (p : Mark) := (N ω).restrict {q | q.1 ≤ p.1}

lemma pastNoise_meas (hw : Measurable w) (hp : Measurable P) :
    Measurable (fun e => pastNoise (w e) (P e)) := by
  refine Measure.measurable_of_measurable_coe _ fun A ha => ?_
  have he : (fun e => pastNoise (w e) (P e) A) =
      fun e => ∫⁻ q, flag (q ∈ A ∧ q.1 ≤ (P e).1) ∂N (w e) := by
    funext e
    rw [pastNoise,Measure.restrict_apply ha,flag_integral _
      (I := fun q => q ∈ A ∧ q.1 ≤ (P e).1)
      (ha.inter (measurableSet_le measurable_fst measurable_const))]
    rfl
  rw [he]
  exact mN hw (F := fun e q => flag (q ∈ A ∧ q.1 ≤ (P e).1))
    (mflag ((measurable_snd ha).inter (measurableSet_le measurable_snd.fst
      (hp.fst.comp measurable_fst))))

lemma pastNoise_unchanged (a ω) (ht : p.1 < q.1) :
    pastNoise (mark a ω q) p = pastNoise ω p := by
  rw [pastNoise,pastNoise,add_N,Measure.restrict_add,
    Measure.restrict_eq_zero.mpr (show (Measure.dirac q) {z | z.1 ≤ p.1} = 0 from by
      rw [Measure.dirac_apply' _ (measurableSet_le measurable_fst measurable_const),
        indicator_of_notMem (show q ∉ {z : Mark | z.1 ≤ p.1} from ht.not_ge)]),add_zero]

def atOffer (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) : Set (World × Coins) :=
  {v | occurs a U.j i v.1 ∧ offer U a d μ v.1 v.2 (pick a U.j i v.1)}

lemma atOffer_meas (U a d μ i) : MeasurableSet (atOffer U a d μ i) :=
  ((moccurs a U.j i).preimage measurable_fst).inter
    (moffer _ _ _ _ measurable_fst measurable_snd ((mpick _ _ _).comp measurable_fst))

def arrival (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) (v : World × Coins) : Record :=
  let p := pick a U.j i v.1
  (flag (v ∈ atOffer U a d μ i),p,pastNoise v.1 p,prefixCoins i v.2)

lemma arrival_meas (U a d μ i) : Measurable (arrival U a d μ i) := by
  have hm : Measurable (fun v : World × Coins => pick a U.j i v.1) :=
    (mpick a U.j i).comp measurable_fst
  exact (mflag (I := fun v => v ∈ atOffer U a d μ i) (atOffer_meas ..)).prodMk
    (hm.prodMk ((pastNoise_meas measurable_fst hm).prodMk
      ((prefixCoins_meas i).comp measurable_snd)))

@[instance_reducible] def info (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) :=
  MeasurableSpace.comap (arrival U a d μ i) inferInstance

lemma info_le (U a d μ i) : info U a d μ i ≤ inferInstanceAs (MeasurableSpace (World × Coins)) :=
  (arrival_meas U a d μ i).comap_le

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.pastNoise_unchanged
#print axioms StableHeat.Selection.Randomized.arrival_meas
#print axioms StableHeat.Selection.Randomized.info_le

