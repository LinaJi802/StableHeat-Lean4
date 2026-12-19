import checks.GuardCut
import checks.Shield

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

omit m in
lemma first_reaches (ht : 0 ≤ T) (he : u ≤ T)
    (hg : guardCut T δ X w₀ < u)
    (hr : Tendsto (fun r => X r w₀) (𝓝[≥] (guardCut T δ X w₀))
      (𝓝 (X (guardCut T δ X w₀) w₀))) :
    X (guardCut T δ X w₀) w₀ ≤ δ := by
  let v := guardCut T δ X w₀
  by_contra! h
  obtain ⟨r,hv,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hr.eventually (lt_mem_nhds h))
  have hn : T ∈ guardSet T δ X w₀ := Or.inl rfl
  have hh : sInf (guardSet T δ X w₀) < min u r := lt_min hg hv
  obtain ⟨x,hx,hxr⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem hn) hh
  have hl : v ≤ x := csInf_le ⟨0,guard_bdd ht _ _ _⟩ hx
  have hb : δ < X x w₀ := hs ⟨hl,(lt_min_iff.mp hxr).2⟩
  rcases hx with rfl|⟨_,_,_,h'⟩
  · exact he.not_gt (lt_min_iff.mp hxr).1
  exact h'.not_ge hb.le

def absStop (T d : ℝ) (X : Track Ω) (σ : Ω → ℝ) (w : Ω) :=
  min (σ w) (guardCut T (-d) (fun r u => -|X r u|) w)

lemma absStop_cut [ℱ.IsRightContinuous] (hσ : Cutoff ℱ T σ)
    (hm : ∀ t ∈ Icc (0:ℝ) T, Measurable[ℱ t] (X t)) (d : ℝ) :
    Cutoff ℱ T (absStop T d X σ) :=
  hσ.take (guard_stop hσ.time _ (fun t ht => ((show Measurable (fun x : ℝ => |x|) by fun_prop).comp (hm t ht)).neg))

def exceeds (d : ℝ) (X : Track Ω) (σ : Ω → ℝ) : Set Ω :=
  {w | ∃ r ∈ Icc (0:ℝ) (σ w), d < |X r w|}

def rightUpTo (X : Track Ω) (σ : Ω → ℝ) (w : Ω) :=
  ∀ t ∈ Ico (0:ℝ) (σ w), Tendsto (fun r => X r w) (𝓝[≥] t) (𝓝 (X t w))

lemma hits_maximum [ℱ.IsRightContinuous] (hσ : Cutoff ℱ T σ)
    (hm : ∀ t ∈ Icc (0:ℝ) T, Measurable[ℱ t] (X t))
    (hr : rightUpTo X σ w₀) (hv : w₀ ∈ exceeds d X σ) :
    d ≤ |X (absStop T d X σ w₀) w₀| := by
  let L := fun r u => -|X r u|
  let g := guardCut T (-d) L w₀
  have ht := hσ.range w₀
  change d ≤ |X (min (σ w₀) g) w₀|
  rcases lt_or_ge g (σ w₀) with h|h
  · rw [min_eq_right h.le]
    have h₁ : 0 ≤ g := ((guard_stop hσ.time (-d) (X := L)
      (fun r hs => ((show Measurable (fun x : ℝ => |x|) by fun_prop).comp (hm r hs)).neg)).range w₀).1
    exact neg_le_neg_iff.mp (first_reaches (X := L) (δ := -d) (w₀ := w₀)
      hσ.time ht.2 h (hr g ⟨h₁,h⟩).abs.neg)
  obtain ⟨t,hr',hd⟩ := hv
  rw [min_eq_left h]
  rcases hr'.2.eq_or_lt with he|he
  · rw [←he]
    exact hd.le
  have hu : Tendsto (fun r => L r w₀) (𝓝[Icc t T] t) (𝓝 (L t w₀)) :=
    ((hr t ⟨hr'.1,he⟩).abs.neg).mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)
  have hh := guard_lower (X := L) (w₀ := w₀) (δ := -d)
    hr'.1 (he.trans_le h) hu (he.trans_le ht.2)
  exact (hd.not_ge (neg_le_neg_iff.mp hh)).elim

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.first_reaches
#print axioms StableHeat.Growth.Sampling.Quadratic.absStop_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.hits_maximum

