import checks.HeatAtAcceptance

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

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)

variable {φ : Snapshot → World → ℝ≥0∞} {ψ : Snapshot → ℝ≥0∞} {r : Snapshot}
local notation "Pₐ" => acceptedLaw U a d μ C K i
local notation "ℋ" => information U a d μ i
local notation "𝒲" => Prod.fst ∘ laterSample U a i

open Growth hiding base
variable {Y : ℝ → ℝ≥0∞} {V₀ : ℕ → ℝ → ℝ} {R : States}
local notation "Qₐ" => tiltedAccepted U a d μ C K i

variable {Y₁ : Snapshot → ℝ → ℝ≥0∞} {s : ℝ}
def boundedAt (F : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) := (F x ⊓ (n:ℝ≥0∞)).toReal

lemma boundedAt_spec {F : ℝ → ℝ≥0∞} (hF : Measurable F) : Ascending (boundedAt F) F := by
  let V := boundedAt F
  have hb (n : ℕ) (x : ℝ) : F x ⊓ (n:ℝ≥0∞) ≠ ∞ :=
    ((inf_le_right : F x ⊓ (n:ℝ≥0∞) ≤ _).trans_lt (ENNReal.natCast_ne_top n).lt_top).ne
  refine ⟨?_,?_,?_⟩
  · intro n
    have hm : Measurable (V n) :=
      (hF.inf measurable_const).ennreal_toReal
    refine ⟨BB.of_nonneg hm (fun _ => ENNReal.toReal_nonneg) (C := n) ?_,
      fun _ => ENNReal.toReal_nonneg⟩
    intro x
    simpa [boundedAt] using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (inf_le_right (a := F x))
  · intro i j hij x
    exact ENNReal.toReal_mono (hb j x) (inf_le_inf_left _ (Nat.cast_le.mpr hij))
  intro x
  simp only [boundedAt,ENNReal.ofReal_toReal (hb _ _),← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]


lemma evaluate_with_parameter {E : Type*} [MeasurableSpace E]
    {m : E → State} {f : E → ℝ → ℝ} (hm : Measurable m)
    (hf : Measurable (uncurry f)) (hd : ∀ z, Data (f z)) :
    Measurable (fun z => eval (m z) (f z)) := by
  have hh := mbin hm (F := fun z x => ENNReal.ofReal (f z x)) hf.ennreal_ofReal
  convert hh.ennreal_toReal using 1
  funext z
  rw [← ofReal_integral_eq_lintegral_ofReal (hd z).integrable
    (ae_of_all _ (hd z).nn),ENNReal.toReal_ofReal (integral_nonneg (hd z).nn)]
  rfl

def observedTest (a d t : ℝ) (Y₁ : Snapshot → ℝ → ℝ≥0∞) (r : Snapshot) (w : World) :=
  limitedRead (boundedAt (Y₁ r)) (runPair a d t r w)

lemma observedTest_meas (a d t) (hY : Measurable (uncurry Y₁)) :
    Measurable (uncurry (observedTest a d t Y₁)) := by
  have hR := runPair_meas a d t
  refine Measurable.iSup fun n => ?_
  let f : Snapshot × World → ℝ → ℝ := fun z => boundedAt (Y₁ z.1) n
  have hf : Measurable (uncurry f) :=
    ((hY.comp (measurable_fst.fst.prodMk measurable_snd)).inf measurable_const).ennreal_toReal
  have hd : ∀ z, Data (f z) := fun z =>
    (boundedAt_spec (F := Y₁ z.1) (hY.comp (measurable_const.prodMk measurable_id'))).data n
  exact (((evaluate_with_parameter hR.fst hf hd).sub
    (evaluate_with_parameter hR.snd hf hd)).div (Cut.mnet hR)).ennreal_ofReal

lemma heat_parameter (t) (hY : Measurable (uncurry Y₁)) :
    Measurable (uncurry fun r => positiveHeat t (Y₁ r)) := by
  have hm : Measurable (fun z : (Snapshot × ℝ) × ℝ => Y₁ z.1.1 (z.1.2 + √t * z.2)) :=
    hY.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add (measurable_const.mul measurable_snd)))
  exact hm.lintegral_prod_right

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.boundedAt_spec
#print axioms StableHeat.Selection.Randomized.evaluate_with_parameter
#print axioms StableHeat.Selection.Randomized.observedTest_meas
#print axioms StableHeat.Selection.Randomized.heat_parameter

