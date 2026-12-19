import checks.MovingDrifts

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

def Covered (X Y : Path Ω) (u u' : Density Ω) (a h : ℝ) (w : (ℝ × ℝ) × Ω) (E : ℝ) :=
  ∃ M, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) E),
    Patch a h M (testGap X Y a h w t) (remaining h w t) w.1.2
      (u (oldTime h w t) w.2) (u' (oldTime h w t) w.2)

theorem Live.covered (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (hp : Cad (fun s => X s b₀.2)) :
    Covered X Y u u' a h b₀ (S₀).E := by
  obtain ⟨B,hB⟩ := L.cut_bound hw hz.1 hp
  obtain ⟨ε,hε,hd⟩ := L.separated_test (Z := Z) hw hz.1
  refine ⟨B,?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hq : ∀ᵐ t : ℝ ∂volume, t ≠ (S₀).E := by rw [ae_iff]; simp
  filter_upwards [L.onPath.zoom hw L.inRect.1,ae_reclock hw L.inRect.1 L.onPath.2,hq]
    with t h₁ h₂ hn hv
  have he : t ∈ Icc (0:ℝ) (spanTime h b₀.1.1) :=
    ⟨hv.1.le,hv.2.trans (L.bounds (Z:=Z) hw).2.2⟩
  have ht : remaining h b₀ t ∈ Icc h 2 := by
    have ha := (hw.actual L.inRect.1 he).1
    unfold remaining oldTime
    constructor
    · linarith only [ha.2]
    · linarith only [ha.1,hw.step.2,L.inRect.1.2]
  have hh := L.small (Z:=Z) hw hs hz.2 ⟨he.1,lt_of_le_of_ne hv.2 hn⟩
  obtain ⟨S,hS⟩ := h₁ he
  exact ⟨S,hw.alpha,ht,hw.step.1,hS _,hε.trans_le (hd t he).1,
    hh.trans (by linarith [hw.step.2]),by rw [oldTime,(h₂ he).1.total]; exact hB _ he⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.covered

