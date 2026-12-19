import StableHeat.Product.Charge

/-! A countable success event, measurable jointly in time, location and initial pair. -/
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

variable {X Y₀ : ℝ → States}

structure Target where
  β : ℝ
  z : ℝ
  K : ℝ
  C : ℝ
  δ : ℝ
  b : ℝ
  hβ : 0 < β
  hz : 0 < z
  hk : 0 < K
  hl : Lenses C
  time : Timing C δ b

def walk (a d : ℝ) (u : States) (ω : World) (t : ℝ) := evolve a d u t ω
def regularPair (X : ℝ → States) : Prop :=
  IsRightContinuous (fun t => X (max t 0))

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → States} {w : Ω → World}
  {τ ξ' : Ω → ℝ} {W₀ : Ω → ℝ → States}

lemma mnet (hu : Measurable U) : Measurable fun i => net (U i) :=
  (mass_meas.comp hu.fst).sub (mass_meas.comp hu.snd)
lemma mwalk (a d) (hu : Measurable U) (hw : Measurable w) (ht : Measurable τ) :
    Measurable fun i => walk a d (U i) (w i) (τ i) :=
  (mstate_of _ _ hu.fst ht hw).prodMk (mstate_of _ _ hu.snd ht hw)
lemma mlocalTest (r) (hu : Measurable U) (hx : Measurable ξ') :
    Measurable fun i => localTest (lens r (ξ' i)) (U i) :=
  (Physical.param_eval hu.fst (f := fun i => lens r (ξ' i))
    (mlens _ (hx.comp measurable_fst) measurable_snd)).sub
    (Physical.param_eval hu.snd (f := fun i => lens r (ξ' i))
      (mlens _ (hx.comp measurable_fst) measurable_snd))

namespace Target
variable (H : Target)
def floor (H : Target) := H.z*(1/2 : ℝ)^H.β
def span (H : Target) (i : ℕ) := 2*dwell H.b H.δ (grid i)
lemma floor_pos : 0 < H.floor := mul_pos H.hz (by positivity)
lemma range (i) : H.span i ∈ Icc (0:ℝ) (1/4) :=
  ⟨(H.time.window (Mix.grid_mem _)).1,by
    unfold span; linarith only [(H.time.duration (Mix.grid_mem i)).2]⟩

def record (H : Target) (x T : ℝ) (X : ℝ → States) : Prop :=
  (∀ q, H.z*(checkTime 0 T q)^H.β ≤ net (X (checkTime 0 T q)) ∧
    net (X (checkTime 0 T q)) ≤ H.K) ∧
  ∀ i q, net (X (checkTime 0 (H.span i) q)) ≤
    2*localTest (lens (grid i) x) (X (checkTime 0 (H.span i) q))

def success (H : Target) (a d x T : ℝ) (u : States) : Set World :=
  {ω | H.record x T (walk a d u ω)}

lemma mrecord (ht : Measurable τ) (hx : Measurable ξ')
    (hw : ∀ v : Ω → ℝ, Measurable v → Measurable fun i => W₀ i (v i)) :
    MeasurableSet {i | H.record (ξ' i) (τ i) (W₀ i)} := by
  simp only [record,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_)
  · have hm : Measurable fun i => checkTime 0 (τ i) q := ht.min measurable_const
    have hn := mnet (hw _ hm)
    refine (measurableSet_le ?_ hn).inter (measurableSet_le hn measurable_const)
    unfold checkTime
    fun_prop
  · have hu := hw (fun _ => checkTime 0 (H.span i) q) measurable_const
    exact measurableSet_le (mnet hu) (measurable_const.mul (mlocalTest _ hu hx))

lemma read (a d x u) (ht : 1/2 ≤ T) :
    MeasurableSet[flow a T] (H.success a d x T u) := by
  have hw (s) (hs : s ≤ T) : Measurable[flow a T] (evolve a d u s) :=
    ((adapted a d u.1 s).mono ((flow a).mono hs) le_rfl).prodMk
      ((adapted a d u.2 s).mono ((flow a).mono hs) le_rfl)
  let : MeasurableSpace World := flow a T
  simp only [success,record,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_)
  · have hn := mnet (hw (checkTime 0 T q) (min_le_left ..))
    exact (measurableSet_le measurable_const hn).inter (measurableSet_le hn measurable_const)
  · have hi := H.range i
    have hu := hw (checkTime 0 (H.span i) q) ((check_mem hi.1 q).2.trans
      (hi.2.trans (by linarith only [ht])))
    exact measurableSet_le (mnet hu) (measurable_const.mul
      (mlocalTest (grid i) hu (measurable_const (a := x))))

end Target
end StableHeat.Cut
