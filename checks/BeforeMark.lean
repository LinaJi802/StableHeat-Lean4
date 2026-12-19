import checks.PairedJumps

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper
variable {ξ : Mark} {H : Twin N μ η X Y u u'}

def beforeGap (X Y : Path Ω) (a h t x s : ℝ) (w : Ω) :=
  difference (Paper.prior X w s) (Paper.prior Y w s) (cone a (t+h) x s)

def beforeG (X Y : Path Ω) (a z h t x s : ℝ) (w : Ω) :=
  Laplace.score a z (t+h) x s (Paper.prior X w s) (Paper.prior Y w s)

def beforeB (X Y : Path Ω) (u u' : Density Ω) (a h t x : ℝ) (w : Ω) (p : Mark) :=
  boost (beforeGap X Y a h t x p.1 w)
    (dx a (cone a (t+h) x p.1) (u p.1 w) (u' p.1 w) p.2.1) p.2.2

def changeAt (X Y : Path Ω) (u u' : Density Ω) (a b h t x : ℝ) (w : Ω) (p : Mark) :=
  exp (-(bg a (cone a (t+h) x p.1) (u' p.1 w) p.2.1 * p.2.2)) *
    (1+b*beforeB X Y u u' a h t x w p)

omit m [IsProbabilityMeasure P] in
lemma prior_limit (hc : IsCadlag (fun r => X (max r 0) w₀)) (hs : 0 < s) :
    Tendsto (fun r => X r w₀) (𝓝[<] s) (𝓝 (Paper.prior X w₀ s)) := by
  refine (hc.tendsto_nhdsLT_leftLim s).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs)] with r hr
  exact congrArg (fun t => X t w₀) (max_eq_left hr)

omit m [IsProbabilityMeasure P] in
theorem before_limit (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : s ∈ Ioc 0 t)
    (hx : IsCadlag (fun r => X (max r 0) w₀)) (hy : IsCadlag (fun r => Y (max r 0) w₀))
    (z x) :
    Tendsto (fun r => Laplace.G X Y a z h t x r w₀) (𝓝[<] s)
      (𝓝 (beforeG X Y a z h t x s w₀)) := by
  have h₁ : Tendsto (fun r => t+h-r) (𝓝[<] s) (𝓝 (t+h-s)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.const_sub (t+h)
  have hr : 0 < t+h-s := by linarith [hs.2]
  exact ((Laplace.moving_lim ha (prior_limit hy hs.1) h₁ hr x).sub
    (Laplace.moving_lim ha (prior_limit hx hs.1) h₁ hr x)).div_const z

omit m [IsProbabilityMeasure P] in
lemma before_pos (hz : 0 < z) (hg : 0 < beforeG X Y a z h t x s w₀) :
    0 < beforeGap X Y a h t x s w₀ := by
  rw [beforeG,Laplace.score_eq] at hg
  have hu := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hz).mp hg) (exp_pos _).le
  exact neg_neg_iff_pos.mp (exp_lt_one_iff.mp (sub_pos.mp hu))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.prior_limit
#print axioms StableHeat.Growth.Sampling.before_limit
#print axioms StableHeat.Growth.Sampling.before_pos

