import StableHeat.Paper.Diagonal

/-! Elementary operations for the local integral, with the Poisson measure fixed. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}


namespace LocalIntegral

lemma congr (h : LocalIntegral N s t F X) (he : X =ᵐ[P] Y) :
    LocalIntegral N s t F Y := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  exact ⟨h.field,D,Z,U,hz,hc,(hx.and he).mono fun w hw => by
    rw [← hw.2]; exact hw.1⟩

lemma zero (N : Noise a P ℱ) (s t) :
    LocalIntegral N s t (fun _ _ => 0) (fun _ => 0) := by
  have hz := Elementary.zero (N := N) (positive := False) (t := t) s
  refine ⟨hz.finiteAction,_,_,_,fun _ => hz,?_,ae_of_all _ fun _ => tendsto_const_nhds⟩
  simp [charge,toll]

lemma neg (h : LocalIntegral N s t F X) :
    LocalIntegral N s t (fun w p => -F w p) (fun w => -X w) := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  refine ⟨h.field.neg,_,_,_,fun n => (hz n).neg,?_,hx.mono fun _ hw => hw.neg⟩
  simpa only [charge,toll,neg_sub_neg,abs_sub_comm (F _ _) (D _ _ _)] using hc

lemma add (h : LocalIntegral N s t F X) (k : LocalIntegral N s t G Y) :
    LocalIntegral N s t (fun w p => F w p + G w p) (fun w => X w+Y w) := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  obtain ⟨E,V,W,hv,hd,hy⟩ := k.approx
  choose T R hh ht using fun n => (hz n).add (hv n)
  refine ⟨h.field.add k.field,_,_,_,hh,?_,?_⟩
  · filter_upwards [hc,hd,h.field.finite,k.field.finite] with w hu hw hf hg
    have hi := (hu.add hw).const_mul 4
    rw [add_zero,mul_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun _ => charge_nn _ _ _ _) (fun n => ?_)
    have hd' := (hz n).finiteAction
    have he' := (hv n).finiteAction
    have h₁ := as_budget (mod_int (hd'.at_mark w) (h.field.at_mark w)
      ((hz n).properties w).2.2.1 hf)
    have h₂ := as_budget (mod_int (he'.at_mark w) (k.field.at_mark w)
      ((hv n).properties w).2.2.1 hg)
    have hm := ((hd'.add he').at_mark w).sub ((h.field.add k.field).at_mark w)
    refine (((h₁.add h₂).scale (by norm_num : (0:ℝ) ≤ 4)).mono
      (toll_cont.measurable.comp hm) (ae_of_all _ fun _ => toll_nn _) ?_).le
    refine ae_of_all _ fun p => ?_
    simp only [comp_apply,Pi.sub_apply]
    rw [show D n w p + E n w p - (F w p + G w p) = (D n w p-F w p)+(E n w p-G w p) by ring]
    exact κ_sum _ _
  · filter_upwards [hx,hy,ae_all_iff.mpr ht] with w hu hw he
    exact (hu.add hw).congr' (Eventually.of_forall fun n => (he n).symm)

lemma extend (h : LocalIntegral N s t F X) (ht : t ≤ r) :
    LocalIntegral N s r F X := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  exact ⟨h.field,D,Z,U,fun n => (hz n).extend ht,hc,hx⟩

lemma earlier (h : LocalIntegral N r t F X) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    LocalIntegral N s t F X := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  exact ⟨h.field,D,Z,U,fun n => (hz n).earlier hs hr ht,hc,hx⟩

lemma join (h : LocalIntegral N s r F X) (k : LocalIntegral N r t G Y)
    (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) :
    LocalIntegral N s t (fun w p => F w p + G w p) (fun w => X w + Y w) :=
  (h.extend ht).add (k.earlier hs hr ht)

lemma branch (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[ℱ s] B)
    (h : LocalIntegral N s t F X) (k : LocalIntegral N s t G Y) :
    LocalIntegral N s t (B.piecewise F G) (B.piecewise X Y) := by
  classical
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  obtain ⟨E,V,W,hv,hd,hy⟩ := k.approx
  refine ⟨⟨?_,?_⟩,_,_,_,fun n => .branch B hB (hz n) (hv n),?_,?_⟩
  · convert h.field.meas.piecewise (measurable_fst (ℱ.le _ _ hB)) k.field.meas using 1
    · ext p; by_cases hw : p.1 ∈ B <;> simp [uncurry,hw]
    · exact Classical.decPred _
  · filter_upwards [h.field.finite,k.field.finite] with w hi hj
    by_cases he : w ∈ B <;> simp [he,hi,hj]
  · filter_upwards [hc,hd] with w hi hj
    by_cases he : w ∈ B
    · simpa only [charge,piecewise_eq_of_mem _ _ _ he] using hi
    · simpa only [charge,piecewise_eq_of_notMem _ _ _ he] using hj
  · filter_upwards [hx,hy] with w hi hj
    by_cases he : w ∈ B <;> simp [he,hi,hj]

end LocalIntegral
end StableHeat.Poisson

