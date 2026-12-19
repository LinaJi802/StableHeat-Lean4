import StableHeat.Absorb.Scale

/-! Heat averaging at a fixed aspect ratio followed by relaxation of
the aspect ratio. This order of limits includes Λ = 1. -/
noncomputable section
namespace StableHeat
open Real Set Filter Topology MeasureTheory SPDE Bands Physical

lemma Budget.short {e : ℝ → ℝ} {x y C : ℝ} (h : Budget (volume.restrict (Ioc 0 y)) e C)
    (hle : x ≤ y) : Budget (volume.restrict (Ioc 0 x)) e C := by
  have hi : IntegrableOn e (Ioc 0 y) := h.int
  have hs : Ioc 0 x ⊆ Ioc 0 y := Ioc_subset_Ioc_right hle
  exact ⟨ae_restrict_of_ae_restrict_of_subset hs h.nn,hi.mono_set hs,
    (setIntegral_mono_set hi h.nn (Eventually.of_forall hs)).trans h.le⟩

namespace Jump.Tune
variable {a H b L C τ T d w ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def Barrier (P : Measure Ω) (X Y : Path Ω) (τ T d w ε : ℝ) :=
  ∀ q : Tune, ∀ h ∈ Ioc 0 ε, d-q.δ*w ≤ deltaF q τ T P X Y h

lemma shrink (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a)
    (hL : 1 ≤ L) (hH : H ∈ Ioc (0:ℝ) 1) (hε : H ≤ ε) (hb : b ∈ Ioc (0:ℝ) 1)
    (hk : Budget (volume.restrict (Ioc 0 (b*H))) ((atH a hL H).k a) (1/2))
    (hd : Barrier P X Y τ T d w ε) (hC : 0 < C)
    (hc : ∀ q : Tune, ∀ h ∈ Ioc (0:ℝ) 1, h^γ a ≤ q.δ →
      flux q τ T P a u v h ≤ q.k a h * deficit q τ T P X Y u v h +
      q.residual C T a P τ u v h) :
    (d-H^γ a*w)*b ≤ 2*(unitCap T*(C/drain a*L^tailExp a + 512*tailAvg T P τ a hL u v H)) := by
  let q := atH a hL H
  have he := mul_le_of_le_one_left hH.1.le hb.2
  have hm := (residual_budget T hx hy ha hτ hl hL hH hC.le).short he
  have hu := (increments q hx hy ha hτ.le ht).absorb (d := d-q.δ*w)
    ⟨mul_pos hb.1 hH.1,he.trans hH.2⟩ hk hm
    (fun _ hh => hd q _ ⟨hh.1,hh.2.trans (he.trans hε)⟩)
    (fun _ hh => hc q _ ⟨hh.1,hh.2.trans (he.trans hH.2)⟩
      (atH_unit ha hL ⟨hh.1,hh.2.trans he⟩))
  rw [← mul_assoc,← mul_assoc 2,show q.δ = H^γ a from atH_δ a hL hH.1] at hu
  exact (mul_le_mul_iff_left₀ hH.1).mp hu

theorem barrier (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a)
    (hε : 0 < ε) (hd : Barrier P X Y τ T d w ε) : d ≤ 0 := by
  obtain ⟨C,hC,hc⟩ := absorption T hx hy ha hτ
  obtain ⟨r,hr,hk⟩ := fixed_fraction ha
  have hbound (L) (hL : 1 ≤ L) :
      d*r ≤ 2*(unitCap T*(C/drain a*L^tailExp a)) := by
    have hu : Tendsto (fun H : ℝ => H^γ a) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (gamma_pos ha)
    have hv := ((tendsto_const_nhds (x := d)).sub (hu.mul_const w)).mul_const r
    have hj : Tendsto (tailAvg T P τ a hL u v) (𝓝[>] 0) (𝓝 0) :=
      low T hx hy ha hτ hl hL
    have hi := (((hj.const_mul 512).const_add (C/drain a*L^tailExp a)).const_mul (unitCap T)).const_mul 2
    rw [zero_mul,sub_zero] at hv
    rw [mul_zero,add_zero] at hi
    refine le_of_tendsto_of_tendsto hv hi ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),Ioc_mem_nhdsGT hε] with H hH h'
    exact shrink hx hy ha hτ ht hl hL hH h'.2 hr (hk H hH.1 hL) hd hC hc
  have hm : Tendsto (fun L : ℝ => L^tailExp a) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr (tail_neg ha))
  have hn := ((hm.const_mul (C/drain a)).const_mul (unitCap T)).const_mul 2
  simp only [mul_zero] at hn
  have hp := ge_of_tendsto hn ((eventually_ge_atTop 1).mono hbound)
  exact nonpos_of_mul_nonpos_left hp hr.1

end Jump.Tune
end StableHeat
