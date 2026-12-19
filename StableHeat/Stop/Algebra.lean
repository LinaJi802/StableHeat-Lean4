import StableHeat.Bridge.Weak

/-! Changing deterministic endpoints and pasting elementary integrals on past events. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function Joint
variable {X Y V : Ω → ℝ} {H : ℕ → Field Ω} {Z : ℕ → Ω → ℝ} {ε C : ℝ}


lemma Elementary.extend (h : Elementary N b t s F X V) (ht : t ≤ r) :
    Elementary N b r s F X V := by
  induction h with
  | zero => exact .zero _
  | branch B hB _ _ ih ik => exact .branch B hB ih ik
  | cons hs hsr hrt hf hn _ ih => exact .cons hs hsr (hrt.trans ht) hf hn ih

lemma Elementary.earlier (h : Elementary N b t r F X V) (hs : 0 ≤ s)
    (hr : s ≤ r) (ht : r ≤ t) : Elementary N b t s F X V := by
  have hz : Slab a s r (fun _ => 0) :=
    ⟨measurable_const,⟨0,by simp⟩,fun _ _ => rfl,by simp⟩
  have he : N.step (fun _ => 0) = fun _ => 0 := by
    ext w; simp [Noise.step,compensated,raw]
  have ha : action (intensity a) (fun _ => 0) = 0 := by simp [action]
  simpa only [he,ha,zero_add] using Elementary.cons hs hr ht hz (fun _ _ => le_rfl) h

lemma IsIntegral.extend (h : IsIntegral N b s t F X) (ht : t ≤ r) :
    IsIntegral N b s r F X := by
  obtain ⟨e⟩ := h
  exact ⟨⟨_,_,_,fun n => (e.simple n).extend ht,e.fieldLimit,e.fieldDom,e.limit,e.dom⟩⟩

lemma IsIntegral.earlier (h : IsIntegral N b r t F X) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    IsIntegral N b s t F X := by
  obtain ⟨e⟩ := h
  exact ⟨⟨_,_,_,fun n => (e.simple n).earlier hs hr ht,e.fieldLimit,e.fieldDom,e.limit,e.dom⟩⟩

lemma IsIntegral.join (h : IsIntegral N b s r F X) (k : IsIntegral N b r t G Y)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    IsIntegral N b s t (fun w p => F w p + G w p) (fun w => X w + Y w) :=
  (h.extend ht).add (k.earlier hs hr ht)

lemma piece_bound {S : Type*} [MeasurableSpace S] {M : Measure S} {x y : S → ℝ}
    {A : Set S} [DecidablePred (· ∈ A)] (hm : MeasurableSet A) (hx : Integrable x M)
    (hy : Integrable y M) : Integrable (A.piecewise x y) M :=
  Integrable.piecewise hm.nullMeasurableSet hx.integrableOn hy.integrableOn

lemma IsIntegral.branch (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[ℱ s] B)
    (h : IsIntegral N b s t F X) (k : IsIntegral N b s t G Y) :
    IsIntegral N b s t (B.piecewise F G) (B.piecewise X Y) := by
  classical
  obtain ⟨l⟩ := h
  obtain ⟨r⟩ := k
  refine ⟨⟨_,_,_,fun n => .branch B hB (l.simple n) (r.simple n),?_,?_,?_,?_⟩⟩
  · filter_upwards [l.fieldLimit,r.fieldLimit] with p hp hq
    by_cases he : p.1 ∈ B <;> simp [he,hp,hq]
  · obtain ⟨A,hA,h₁⟩ := l.fieldDom
    obtain ⟨D,hD,h₂⟩ := r.fieldDom
    refine ⟨_,piece_bound (measurable_fst (ℱ.le _ _ hB)) hA hD,fun n => ?_⟩
    filter_upwards [h₁ n,h₂ n] with p hp hq
    by_cases he : p.1 ∈ B <;> simp [he,hp,hq]
  · filter_upwards [l.limit,r.limit] with w hw hj
    by_cases he : w ∈ B <;> simp [he,hw,hj]
  · obtain ⟨A,hA,h₁⟩ := l.dom
    obtain ⟨D,hD,h₂⟩ := r.dom
    refine ⟨_,piece_bound (ℱ.le _ _ hB) hA hD,fun n => ?_⟩
    filter_upwards [h₁ n,h₂ n] with w hw hj
    simp only [Real.norm_eq_abs] at hw hj
    by_cases he : w ∈ B <;> simp [he,hw,hj]

end StableHeat.Poisson

