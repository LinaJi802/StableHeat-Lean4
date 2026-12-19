import checks.BellTransit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {f g e d : Surface} {b c h x : ℝ}

def blend (b c : ℝ) (f g : Surface) (s y : ℝ) := b * f s y + c * g s y

lemma blend_flow (hf : Flow f d) (hg : Flow g e) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Flow (blend b c f g) (blend b c d e) := by
  let l : Bool → ℝ := fun i => if i then b else c
  let F : Bool → Surface := fun i => if i then f else g
  let D : Bool → Surface := fun i => if i then d else e
  have H : ∀ i, Flow (F i) (D i) := by
    intro i
    cases i
    · exact hg
    exact hf
  have hl : 0 ≤ l := by
    intro i
    cases i
    · exact hc
    exact hb
  convert Ito.combo_flow H hl using 1 <;> ext <;> simp [Ito.combo,F,D,l,blend]

lemma Transit.cont {s : ℝ} (hf : Transit T f d) (hs : s ∈ Icc (0:ℝ) T)
    {l : Filter ℝ} (hl : l ≤ 𝓝[Icc 0 T] s)
    {U : ℝ → State} {μ : State} (hu : Tendsto U l (𝓝 μ)) :
    Tendsto (fun r => SPDE.eval (U r) (f r)) l (𝓝 (SPDE.eval μ (f s))) := by
  have h := hf.vary hs hl hu
  unfold transform at h
  simpa only [Real.log_exp,neg_neg] using (h.log (exp_pos _).ne').neg

lemma Transit.blend (hf : Transit T f d) (hg : Transit T g e)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Transit T (Quadratic.blend b c f g) (Quadratic.blend b c d e) := by
  obtain ⟨F,D,hf',he⟩ := hf.mild
  obtain ⟨G,E,hg',hh⟩ := hg.mild
  refine ⟨(measurable_const.mul hf.meas).add (measurable_const.mul hg.meas),
    (measurable_const.mul hf.term).add (measurable_const.mul hg.term),
    ⟨_,_,blend_flow hf' hg' hb hc,?_⟩,?_⟩
  · intro s hs
    constructor <;> ext <;> simp only [Quadratic.blend,(he s hs).1,(he s hs).2,(hh s hs).1,(hh s hs).2]
  intro s hs l hl U μ hu
  have he' (r) (hr : r ∈ Icc (0:ℝ) T) (ν : State) :
      SPDE.eval ν (Quadratic.blend b c f g r) = b*SPDE.eval ν (f r) + c*SPDE.eval ν (g r) := by
    unfold Quadratic.blend
    rw [eval_add _ ((hf.data hr).toBB.scale _) ((hg.data hr).toBB.scale _),
      eval_scale,eval_scale]
  unfold transform
  rw [he' _ hs]
  apply Tendsto.rexp
  apply Tendsto.neg
  apply (((hf.cont hs hl hu).const_mul b).add ((hg.cont hs hl hu).const_mul c)).congr'
  filter_upwards [hl self_mem_nhdsWithin] with r hr
  exact (he' _ hr _).symm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.blend_flow
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.cont
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.blend

