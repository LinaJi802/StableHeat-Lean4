import StableHeat.Product.Step

/-! Good histories on a finite time grid and the initial product. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}


def clear (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K T : ℝ) (n l : ℕ) : Set World :=
  {ω | ∀ i ≤ l, inside f K (evolve a d u (tick T n i) ω) ∧
    inside g K (evolve a d v (tick T n i) ω)}
def safePair (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K T : ℝ) : Set World :=
  ⋂ n, clear a d u v f g K T n (n+1)

lemma inside_past (a d u) (hf : BB f) (K t) :
    MeasurableSet[flow a t] {ω | inside f K (evolve a d u t ω)} :=
  (measurableSet_le (excess_meas a d u.1 u.2 t) measurable_const).inter
    (measurableSet_le (excess_meas a d u.1 u.2 t) (measurable_const.mul
      (read_tested a d u.1 u.2 hf t)))
lemma clear_past (a d u v) (hf : BB f) (hg : BB g) (K) (ht : 0 ≤ T) (n l) :
    MeasurableSet[flow a (tick T n l)] (clear a d u v f g K T n l) := by
  unfold clear
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  exact (flow a).mono (tick_mono ht n hi) _ ((inside_past a d u hf K _).inter
    (inside_past a d v hg K _))
lemma safe_past (a d u v) (hf : BB f) (hg : BB g) (K) (ht : 0 ≤ T) :
    MeasurableSet[flow a T] (safePair a d u v f g K T) := by
  refine MeasurableSet.iInter fun n => ?_
  exact (flow a).mono (tick_end T n).le _ (clear_past a d u v hf hg K ht n (n+1))

lemma safe_end (he : ω ∈ safePair a d u v f g K T) :
    inside f K (evolve a d u T ω) ∧ inside g K (evolve a d v T ω) := by
  have h := (mem_iInter.mp he 0) (0+1) le_rfl
  rwa [tick_end] at h

lemma clip_zero (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hf : Mask f L)
    (K) : ∀ᵐ ω ∂base a, clip a d u f K 0 ω ≤ net u := by
  filter_upwards [initial ha hd u.1,initial ha hd u.2] with ω h h'
  unfold clip track tested
  rw [h,h']
  exact (cap_mono (hf.mass hu).1 K).trans (hf.mass hu).2

lemma bond_zero (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K) (A : Set World) :
    (∫ ω in A, bond a d u v f g K 0 ω ∂base a) ≤ net u * net v := by
  have hi := bond_int a d u v hf.reg.bb hg.reg.bb hk 0
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ => bond_nn _ _ _ _ _ _ _ _ hk)).trans ?_
  refine (integral_mono_ae hi (integrable_const (net u * net v)) ?_).trans_eq (by simp)
  filter_upwards [clip_zero ha hd hu hf K,clip_zero ha hd hv hg K] with ω h h'
  exact mul_le_mul h h' (cap_nn hk _) hu.nn

end StableHeat.Cut
