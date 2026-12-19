import StableHeat.Selection.Wipe

/-! The score uses the whole past state and its compact containment. Times are restricted to a fixed subinterval so a single terminal time can be used later. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}


def slab := Ioc (1:ℝ) (5/4) ×ˢ Ioc (-1/4:ℝ) (1/4)
lemma slab_meas : MeasurableSet slab := measurableSet_Ioc.prod measurableSet_Ioc
lemma slab_time {v : ℝ × ℝ} (hv : v ∈ slab) : v.1 ∈ Icc (1:ℝ) 2 :=
  ⟨hv.1.1.le,hv.1.2.trans (by norm_num)⟩
lemma slab_space {v : ℝ × ℝ} (hv : v ∈ slab) : |v.2| ≤ 1/4 :=
  abs_le.mpr ⟨by linarith [hv.2.1],hv.2.2⟩

lemma slab_mass : spacetime slab = ENNReal.ofReal (1/8) := by
  rw [spacetime,slab,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (1:ℝ) (5/4) ⊆ Ioi 0 from fun _ h => zero_lt_one.trans h.1),
    Real.volume_Ioc,Real.volume_Ioc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance slab_finite : IsFiniteMeasure (spacetime.restrict slab) :=
  isFiniteMeasure_restrict.mpr (by rw [slab_mass]; exact ENNReal.ofReal_ne_top)

structure Rule where
  H : Bounds
  L : ℝ
  η : ℝ
  j : ℕ
  K : Set State
  compact : IsCompact K
  meas : MeasurableSet K

namespace Rule
variable (U : Rule)
def check (U : Rule) (a x : ℝ) (ν : State) (v : ℝ) :=
  Pass U.H a U.L U.η U.j x ν v ∧ ν ∈ U.K

def gate (U : Rule) (a d : ℝ) (μ : State) (t x : ℝ) :=
  {ω | U.check a x (Cut.state a d μ t ω) (Cut.density a d μ t ω x)}

def score (U : Rule) (a d : ℝ) (μ : State) (ω : World) (t x : ℝ) :=
  wipe t ω ∈ U.gate a d μ t x

def total (U : Rule) (a d : ℝ) (μ : State) :=
  ∫⁻ v in slab, base a (U.gate a d μ v.1 v.2) ∂spacetime

variable {E : Type*} [MeasurableSpace E] {u v : E → ℝ} {F : E → State} {w : E → World}

lemma mcheck (a) (hu : Measurable u) (hf : Measurable F) (hv : Measurable v) :
    MeasurableSet {e | U.check a (u e) (F e) (v e)} :=
  (mpass _ _ _ _ _ hu hf hv).inter (hf U.meas)

lemma mgate (a d μ) (hw : Measurable w) (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {e | w e ∈ U.gate a d μ (u e) (v e)} :=
  U.mcheck a hv (Cut.mstate _ _ _ hu hw) (Cut.mdensity _ _ _ hu hw hv)

lemma mscore (a d μ) (hw : Measurable w) (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {e | U.score a d μ (w e) (u e) (v e)} :=
  U.mgate _ _ _ (mwipe hu hw) hu hv

lemma gate_prob (a d μ) :
    Measurable (fun z : ℝ × ℝ => base a (U.gate a d μ z.1 z.2)) :=
  measurable_measure_prodMk_left (U.mgate a d μ measurable_snd measurable_fst.fst measurable_fst.snd)

lemma score_current (a d μ ω t x z) :
    U.score a d μ (mark a ω (t,x,z)) t x ↔ U.score a d μ ω t x := by
  simp [score,wipe_insert]

lemma score_eq (a d μ t) :
    ∀ᵐ ω ∂base a, ∀ x, U.score a d μ ω t x ↔ ω ∈ U.gate a d μ t x := by
  filter_upwards [wipe_ae a t] with ω he x
  rw [score,he]

lemma score_before (a d μ ω t x p) (hp : t < p.1) :
    U.score a d μ (mark a ω p) t x ↔ U.score a d μ ω t x := by
  simp only [score,wipe_insert,ite_eq_right hp.ne',gate,mem_ofPred_eq,
    Cut.state_before _ _ _ _ _ _ hp,Cut.density,Cut.limit_before _ _ _ _ _ _ _ hp.le]

end Rule
end StableHeat.Selection
