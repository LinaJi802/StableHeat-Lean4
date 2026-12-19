import StableHeat.Cut.Extended

/-!
# A monotone construction on the entire line

Picard iteration of the killed heat flow with positive sources avoids
a measurable choice of first jump times. The strict time cutoff in
propagation means the density is read before each mark.
-/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE SPDE.Dynkin Levy Cloud
open scoped ENNReal

abbrev Values := World → ℝ → ℝ → ℝ≥0∞
def Borel (V : Values) := Measurable (fun p : World × ℝ × ℝ => V p.1 p.2.1 p.2.2)
def Before (a : ℝ) (V : Values) :=
  ∀ ω t x p, t ≤ p.1 → V (mark a ω p) t x = V ω t x

def heat (μ : State) (t x : ℝ) := ENNReal.ofReal (M t x μ)
def survival (a d t : ℝ) := ENNReal.ofReal (exp (-kill a d*t))
def seed (a d : ℝ) (μ : State) (t x : ℝ) :=
  if 0 < t then survival a d t * heat μ t x else 0
def carry (a d t x : ℝ) (p : Mark) :=
  if 0 < p.1 ∧ p.1 < t then survival a d (t-p.1) * ENNReal.ofReal (heatTest (t-p.1) x p.2.1)
  else 0
def pay (a d : ℝ) (V : Values) (ω : World) (p : Mark) :=
  jump a d p.2.2 (V ω p.1 p.2.1)
def action (a d : ℝ) (μ : State) (V : Values) : Values := fun ω t x =>
  seed a d μ t x + ∫⁻ p, carry a d t x p * pay a d V ω p ∂N ω
def iterate (a d : ℝ) (μ : State) : ℕ → Values
  | 0 => 0
  | n+1 => action a d μ (iterate a d μ n)
def limit (a d : ℝ) (μ : State) : Values := fun ω t x => ⨆ n, iterate a d μ n ω t x
def density (a d : ℝ) (μ : State) : Density World := fun t ω x => (limit a d μ ω t x).toReal
def bill (a d : ℝ) (μ : State) (ω : World) := pay a d (limit a d μ) ω

variable {S : Type*} [MeasurableSpace S] {a d : ℝ} {V : Values} {t x : S → ℝ}
  {ω : S → World} {p : S → Mark} {μ : State}

lemma Borel.comp (hv : Borel V) (ho : Measurable ω) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun s => V (ω s) (t s) (x s)) :=
  Measurable.comp hv (ho.prodMk (ht.prodMk hx))

lemma mheat (μ : State) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun s => heat μ (t s) (x s)) :=
  (Physical.mM measurable_const ht hx).ennreal_ofReal

lemma mseed (a d) (μ : State) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun s => seed a d μ (t s) (x s)) := by
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (Measurable.mul (by unfold survival; fun_prop) (mheat μ ht hx)) measurable_const

lemma mcarry (a d) (ht : Measurable t) (hx : Measurable x) (hp : Measurable p) :
    Measurable (fun s => carry a d (t s) (x s) (p s)) := by
  unfold carry survival heatTest Heat.K
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hp.fst).inter
    (measurableSet_lt hp.fst ht)) ?_ measurable_const
  fun_prop

lemma mpay (a d) (hv : Borel V) (ho : Measurable ω) (hp : Measurable p) :
    Measurable (fun s => pay a d V (ω s) (p s)) :=
  mjump _ _ hp.snd.snd (hv.comp ho hp.fst hp.snd.fst)

lemma maction (a d μ) (hv : Borel V) : Borel (action a d μ V) := by
  refine (mseed a d μ measurable_snd.fst measurable_snd.snd).add
    (mN measurable_fst (F := fun q : World × ℝ × ℝ => fun p =>
      carry a d q.2.1 q.2.2 p * pay a d V q.1 p) ?_)
  exact (mcarry a d measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd).mul
    (mpay a d hv measurable_fst.fst measurable_snd)

lemma miter (a d μ n) : Borel (iterate a d μ n) := by
  induction n with
  | zero => exact measurable_const (a := (0:ℝ≥0∞))
  | succ n ih => exact maction a d μ ih

lemma mlimit (a d μ) : Borel (limit a d μ) :=
  Measurable.iSup fun n => miter a d μ n

lemma mbill (a d μ) (ho : Measurable ω) (hp : Measurable p) :
    Measurable (fun s => bill a d μ (ω s) (p s)) := mpay _ _ (mlimit _ _ _) ho hp

end StableHeat.Cut
