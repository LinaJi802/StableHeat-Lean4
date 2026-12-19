import checks.JointCouplingLaw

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

def readMass (Y : ℝ → ℝ≥0∞) (R : States) :=
  (∫⁻ y, Y y ∂((R.1 : Measure ℝ) - (R.2 : Measure ℝ))) / ENNReal.ofReal (net R)

def limitedRead (V : ℕ → ℝ → ℝ) (R : States) :=
  ⨆ n, ENNReal.ofReal (difference R.1 R.2 (V n) / net R)

lemma read_limit (ho : Ordered R) (hp : 0 < net R) (hV : Ascending V₀ Y) :
    readMass Y R = limitedRead V₀ R := by
  let W := fun (n : ℕ) (y : ℝ) => ENNReal.ofReal (V₀ n y)
  have hm (n) : Measurable (W n) := (hV.data n).meas.ennreal_ofReal
  have hh : Monotone W := fun _ _ hij _ => ENNReal.ofReal_mono (hV.mono hij _)
  unfold readMass limitedRead
  simp_rw [hV.sup]
  rw [lintegral_iSup hm hh,ENNReal.div_eq_inv_mul,ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  rw [difference_integral ho (hV.data n).toBB,
    ENNReal.ofReal_div_of_pos hp,ENNReal.div_eq_inv_mul,
    ofReal_integral_eq_lintegral_ofReal (hV.data n).integrable (ae_of_all _ (hV.data n).nn)]

lemma limited_meas (hV : Ascending V₀ Y) : Measurable (limitedRead V₀) :=
  Measurable.iSup fun n => ((((eval_meas (hV.data n).toBB).comp measurable_fst).sub
    ((eval_meas (hV.data n).toBB).comp measurable_snd)).div (Cut.mnet measurable_id')).ennreal_ofReal

lemma Starts.heat (h : Starts a d U r) (ht : t ∈ Icc (0:ℝ) 1) (hy : Measurable Y)
    (hV : Ascending V₀ Y) :
    (∫⁻ w, limitedRead V₀ (runPair a d t r w) ∂fixedQ a d r) =
      positiveHeat t Y r.1.2.1 := by
  refine Eq.trans ?_ (cutoff_positive_origin h.couple h.pin ht hy)
  have := h.couple.prob
  exact lintegral_congr_ae ((CutPair h.couple).represent ht hV).symm

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.read_limit
#print axioms StableHeat.Selection.Randomized.limited_meas
#print axioms StableHeat.Selection.Randomized.Starts.heat

