import StableHeat.Geometric.Joint

/-! The common-noise geometric mean estimate along a bounded pair
of mild test flows, including removal of the regularization. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory Heat SPDE
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a T δ : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State} {f g : Surface}

def system (P : Measure Ω) (a T : ℝ) (f g : Surface) (X Y : Path Ω) (u v : Density Ω) :=
  Ito.sample P a 0 T (turned T false f g) (turned T true f g)
    (turned T false (drift₁ a f) (drift₂ a f g))
    (turned T true (drift₁ a f) (drift₂ a f g)) X Y u v

omit mΩ in
def along (a T : ℝ) (f g : Surface) (u v : Density Ω) (p : Ito.Point Ω) :=
  toll a (f (T-p.1.2)) (g (T-p.1.2)) (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

theorem common (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (h : Inputs a f g) (hT : 0 ≤ T) :
    Integrable (along a T f g u v) (Ito.marks P a 0 T) ∧
      (∫ p, along a T f g u v p ∂Ito.marks P a 0 T) ≤ eval μ (g T) := by
  let S := system P a T f g X Y u v
  have hh i := Ito.family (leg_flow i h) T
  have hm : Measurable S.pre :=
    (Ito.observe_meas (hh false).base (hh true).base hx.predictable hy.predictable).comp
      measurable_fst
  have hj : Measurable S.jump :=
    Ito.jump_meas _ (hh false).base (hh true).base hx.predictable hy.predictable
  have hva : S.Valid := Ito.valid hx hy ha (hh false) (hh true) le_rfl T
  have he : along a T f g u v = fun p => defect (S.pre p) (S.jump p) := by
    funext p
    simp only [S,system,Ito.sample,obs,impact]
    rfl
  rw [he]
  refine remove hm hj hva.pre ?_
  intro δ hd
  have hL : S.Law (geom (ztest δ false) (ztest δ true)) :=
    Ito.mild hx hy ha (leg_flow false h) (leg_flow true h) le_rfl hT le_rfl
      (root_test hd _ _ _ _)
  have hu (i) : ∀ᵐ w ∂S.time, Super (spatial a) (ztest δ i)
      (S.state w) (S.drift w) (fun z => S.jump (w,z)) := by
    filter_upwards [hx.slices le_rfl T,hy.slices le_rfl T] with w hw hv
    simp only [S,system,Ito.sample,obs,impact]
    exact local_super ha hd h _ hw.slice hv.slice i _
  have hl (i) (x) (hn : 0 ≤ x) : 0 < (ztest δ i).val x :=
    hd.trans_le (test_lb hd _ _ x hn)
  let _ : SFinite S.time := by change SFinite (clock P 0 T); infer_instance
  have hc := compensation (S := S) (ν := spatial a) rfl (fun _ _ => rfl)
    hva.state hva.jump (hu false) (hu true) (hl _) (hl _) (shifted_meas hm hj δ) hL
  refine ⟨hc.1,hc.2.trans ?_⟩
  change (∫ ω, (geom (ztest δ false) (ztest δ true)).val (S.left ω) ∂P) ≤ _
  refine (integral_mono_ae (μ := P) hL.left (integrable_const (δ+eval μ (g T))) ?_).trans ?_
  · filter_upwards [hx.initial, hy.initial] with ω h₁ h₂
    exact initial_value hd h h₁ h₂ T
  · simp

end StableHeat.Geometric
