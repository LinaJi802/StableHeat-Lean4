import StableHeat.Atoms.Sides
import StableHeat.Atoms.Uniform

/-! A jump is the difference of its two rational limits.
Uniform convergence on the rational clock controls both limits. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}
open SPDE Joint
variable {d e ε : ℝ} {g z : ℝ → ℝ}

def Across (g : ℝ → ℝ) (t d : ℝ) : Prop :=
  ∃ l r, Tendsto g (Joint.left t) (𝓝 l) ∧ Tendsto g (Joint.right t) (𝓝 r) ∧ r-l = d

lemma Across.congr (h : Across g t d)
    (hl : g =ᶠ[Joint.left t] z) (hr : g =ᶠ[Joint.right t] z) : Across z t d := by
  obtain ⟨l,r,ht,hu,he⟩ := h
  exact ⟨l,r,ht.congr' hl,hu.congr' hr,he⟩

omit [IsProbabilityMeasure P] in
lemma prefix_jump (N : Noise a P ℱ) {w : Ω}
    (hi : Integrable (F w) (N.N w)) (hj : Integrable (F w) (intensity a)) (t : ℝ) :
    Across (fun r => prefixValue N F r w) t (∫ p in Cloud.level t, F w p ∂N.N w) := by
  refine ⟨_,_,((before_left hi t).sub (before_left hj t)).mono_left
    (nhdsWithin_mono _ inter_subset_right),
    ((before_right hi t).sub (before_right hj t)).mono_left
    (nhdsWithin_mono _ inter_subset_right),?_⟩
  rw [sub_sub_sub_comm,before_diff hi,before_diff hj,Measure.restrict_eq_zero.mpr
    (Cloud.level_zero a t),integral_zero_measure,sub_zero]

lemma limit_close {l : Filter ℝ} [l.NeBot] (hg : Tendsto g l (𝓝 d))
    (hz : Tendsto z l (𝓝 e)) (he : ∀ᶠ r in l, |g r-z r| ≤ ε) :
    |d-e| ≤ ε := le_of_tendsto (hg.sub hz).abs he

lemma side_grid {S : Set ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    ∀ᶠ r in 𝓝[rat ∩ S] t, r ∈ clockGrid T := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds ht.1 ht.2)] with r hr he
  exact .inr ⟨hr.1,he⟩

lemma Across.close (hz : Across z t e) (hg : Across g t d) (ht : t ∈ Ioo (0:ℝ) T)
    (he : ∀ r ∈ clockGrid T, |z r-g r| ≤ ε) : |e-d| ≤ ε+ε := by
  obtain ⟨l,r,hl,hr,rfl⟩ := hz
  obtain ⟨u,v,hu,hv,rfl⟩ := hg
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (limit_close hr hv ((side_grid ht).mono he))
    (limit_close hl hu ((side_grid ht).mono he)))

lemma Across.limit {Z : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hg : Across g t d) (ht : t ∈ Ioo (0:ℝ) T)
    (hz : ∀ n, Across (Z n) t (c n)) (hc : Tendsto c atTop (𝓝 e))
    (he : ∀ᶠ n in atTop, ∀ r ∈ clockGrid T, |Z n r-g r| ≤ mesh n) :
    d = e := by
  have hm := tendsto_nhds_of_tendsto_nhdsWithin mesh_limit
  have hh : |e-d| ≤ 0+0 := le_of_tendsto_of_tendsto (hc.sub_const d).abs (hm.add hm)
    (he.mono fun n h => (hz n).close hg ht h)
  rw [zero_add,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh.symm

lemma SimpleMarks.slice_limit {F : ℕ → Mark → ℝ} (h : SimpleMarks ν)
    (hl : ∀ p, ν {p} ≠ 0 → Tendsto (fun n => F n p) atTop (𝓝 (f p))) (t) :
    Tendsto (fun n => ∫ p in Cloud.level t, F n p ∂ν) atTop
      (𝓝 (∫ p in Cloud.level t, f p ∂ν)) := by
  by_cases ht : ∀ p : Mark, p.1 = t → ν {p} = 0
  · simp only [Measure.restrict_eq_zero.mpr (h.empty ht),integral_zero_measure]
    exact tendsto_const_nhds
  push Not at ht
  obtain ⟨p,rfl,hp⟩ := ht
  simp only [h.level_eq hp,integral_dirac]
  exact hl p hp

end StableHeat.Poisson
