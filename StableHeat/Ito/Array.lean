import StableHeat.Ito.Majorant

/-! Coordinate observations, drifts and the simultaneous mark at a
density time. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec)

variable {ι Ω : Type*} {f g d e : ι → Surface} {u v : Density Ω}
  {X Y : Path Ω} {a B : ℝ}

structure Family (f d : ι → Surface) : Prop where
  base : ∀ i, Field (f i)
  nn : ∀ i r y, 0 ≤ f i r y
  term : ∀ i, Field (d i)

def endpoint (f g : ι → Surface) (X Y : Path Ω) (r : ℝ) (ω : Ω) : Vec ι :=
  fun i => eval (X r ω) (f i r) + eval (Y r ω) (g i r)
def values (f g : ι → Surface) (r : ℝ) (b c : ℝ → ℝ) : Vec ι :=
  fun i => pair b (f i r) + pair c (g i r)
def observe (f g : ι → Surface) (u v : Density Ω) (w : Ω × ℝ) :=
  values f g w.2 (u w.2 w.1) (v w.2 w.1)
def increments (a : ℝ) (f g : ι → Surface) (r : ℝ) (b c : ℝ → ℝ) (y z : ℝ) : Vec ι :=
  fun i => amp a (f i r) (g i r) b c y * z
def jump (a : ℝ) (f g : ι → Surface) (u v : Density Ω) (p : Point Ω) :=
  increments a f g p.1.2 (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2.1 p.2.2

variable [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}

def sample (P : Measure Ω) (a s t : ℝ) (f g d e : ι → Surface) (X Y : Path Ω)
    (u v : Density Ω) : Jet.Sample ι Ω (Ω × ℝ) (Point Ω) :=
  ⟨P,clock P s t,marks P a s t,endpoint f g X Y s,endpoint f g X Y t,
    observe f g u v,observe d e u v,fun p => observe f g u v p.1,jump a f g u v⟩

omit m in
lemma endpoint_nn (hf : Family f d) (hg : Family g e) (X Y : Path Ω) (r ω) :
    0 ≤ endpoint f g X Y r ω := fun i =>
  add_nonneg (eval_nn _ (hf.nn i _)) (eval_nn _ (hg.nn i _))

lemma endpoint_meas (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    {r : ℝ} (hx : Measurable (X r)) (hy : Measurable (Y r)) :
    Measurable (endpoint f g X Y r) :=
  Measurable.of_eval fun i => ((eval_meas ((hf i).bb r)).comp hx).add
    ((eval_meas ((hg i).bb r)).comp hy)

omit m in
lemma observe_nn (hf : Family f d) (hg : Family g e) (hu : ∀ r ω y, 0 ≤ u r ω y)
    (hv : ∀ r ω y, 0 ≤ v r ω y) (w) : 0 ≤ observe f g u v w := fun i =>
  add_nonneg (integral_nonneg fun _ => mul_nonneg (hu _ _ _) (hf.nn i _ _))
    (integral_nonneg fun _ => mul_nonneg (hv _ _ _) (hg.nn i _ _))

lemma pair_time {φ : Surface} (h : Field φ) (hu : Predictable ℱ u) :
    Measurable (fun w : Ω × ℝ => pair (u w.2 w.1) (φ w.2)) := by
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => u p.1.2 p.1.1 p.2 * φ p.1.2 p.2) :=
    (uncurried hu).mul (h.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma observe_meas (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (observe f g u v) :=
  Measurable.of_eval fun i => (pair_time (hf i) hu).add (pair_time (hg i) hv)

lemma jump_meas (a) (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (jump a f g u v) := by
  have key (φ : Surface) (h : Field φ) {w : Density Ω} (hw : Predictable ℱ w) :
      Measurable (fun p : Point Ω => φ p.1.2 p.2.1 * root a (w p.1.2 p.1.1 p.2.1)) :=
    (h.meas.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      (((uncurried hw).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).pow_const (1/a))
  exact Measurable.of_eval fun i => ((key _ (hf i) hu).add (key _ (hg i) hv)).mul
    (measurable_snd.comp measurable_snd)

variable [Fintype ι]
lemma uniform (hf : ∀ i, Field (f i)) : ∃ B ≥ 0, ∀ i t, Bounded B (f i t) := by
  choose C hC hc using fun i => (hf i).bound
  refine ⟨∑ i, C i,Finset.sum_nonneg fun _ _ => hC _,fun i t =>
    ⟨((hf i).space t).measurable,fun x => (hc i t x).trans ?_⟩⟩
  exact Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)

lemma simultaneous (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i)) :
    ∃ B ≥ 0, (∀ i t, Bounded B (f i t)) ∧ ∀ i t, Bounded B (g i t) := by
  obtain ⟨C,hc,hC⟩ := uniform hf
  obtain ⟨D,_,hD⟩ := uniform hg
  exact ⟨max C D,hc.trans (le_max_left _ _),fun i t => (hC i t).mono (le_max_left _ _),
    fun i t => (hD i t).mono (le_max_right _ _)⟩

end StableHeat.SPDE.Ito
