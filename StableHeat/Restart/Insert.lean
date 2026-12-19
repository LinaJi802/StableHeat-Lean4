import StableHeat.Restart.Atom

/-! Restart when an arbitrary mark is inserted at the splitting time. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


lemma raw_insert (a d μ ω) (hp : 0 < p.1) :
    rawState a d μ p.1 (mark a ω p) =
      rawState a d μ p.1 ω + bill a d μ ω p • Measure.dirac p.2.1 := by
  ext A hA
  rw [add_apply,rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,
    show N (mark a ω p) = N ω + Measure.dirac p from add_N _ _ _,
    lintegral_add_measure,lintegral_dirac,add_assoc]
  have he : response a d μ p.1 (mark a ω p) p = bill a d μ ω p • Measure.dirac p.2.1 := by
    simp [response,hp,survival,diffuse,atom,bill_insert]
  rw [he]
  congr 2
  apply lintegral_congr
  intro q
  by_cases hq : q.1 ∈ Ioc 0 p.1
  · rw [response,response,ite_eq_left hq,ite_eq_left hq,bill,pay,
      limit_before _ _ _ _ _ _ p hq.2]
    rfl
  · simp [response,hq]

lemma Continuation.insert (R : Continuation a d μ ω s ν ϖ)
    (hs : 0 < s) (x z) {v : ℝ} (hv : bill a d μ ω (s,x,z) = ENNReal.ofReal v) :
    Continuation a d μ (mark a ω (s,x,z)) s (place ν x v) ϖ := by
  refine ⟨R.ha,R.hs,?_,?_⟩
  · rw [place_raw,R.start,raw_insert _ _ _ _ (p := (s,x,z)) hs,hv]
  · rw [mark,add_N,recent_add,ite_eq_right (lt_irrefl s),R.tail]

lemma Continuation.jump (R : Continuation a d μ ω s ν ϖ)
    (hw : Good a d μ ω) (hd : 0 ≤ d) (hs : 0 < s) (x) (hz : 0 ≤ z) :
    Continuation a d μ (mark a ω (s,x,z)) s
      (place ν x (J a d (density a d μ s ω x) z)) ϖ :=
  R.insert hs x z (jump_real R.ha hd hz (hw.finite_limit R.ha hd _ _))

end StableHeat.Cut
