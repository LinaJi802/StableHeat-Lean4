import Std

/-!
# Coefficient bounds in Proposition 2.14 of stable_1222.tex

This calculation starts with C, D and the rational functions in lines
1449–1498. Each polynomial is the list of its rational coefficients,
beginning with its constant term. No precomputed Taylor coefficients are used.

The eight theorems determine a minimizing degree and the integer part of
10^6 times its coefficient. They check the arithmetic in lines 1499–1533.
The analytic use of these bounds and the endpoint α = 2 are separate questions.
-/

namespace StableHeat.AnalyticTable1222

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Poly := List Rat

def coeff (p : Poly) (i : Nat) : Rat := p[i]?.getD 0

def add : Poly → Poly → Poly
  | [], q => q
  | x :: p, [] => x :: p
  | x :: p, y :: q => (x + y) :: add p q

def scale (a : Rat) (p : Poly) : Poly := p.map (fun c => a * c)

def shift : Poly → Poly
  | [] => []
  | x :: p => 0 :: x :: p

def mul : Poly → Poly → Poly
  | [], _ => []
  | x :: p, q => add (scale x q) (shift (mul p q))

def power (p : Poly) : Nat → Poly
  | 0 => [1]
  | i+1 => mul p (power p i)

def derivative (p : Poly) : Poly :=
  p.tail.zipIdx.map fun (a, i) => ((i + 1 : Nat) : Rat) * a

local infixl:65 " +ₚ " => add
local infixl:70 " *ₚ " => mul

def A : Rat := 367/500
def p : Rat := 10/9
def C : Poly := [1, 1/2, 71/1000]
def D : Poly := [1, 71/500]

def M : Poly :=
  [19/40, 1/6] *ₚ C *ₚ C +ₚ [21/40, -4/3] *ₚ C *ₚ derivative C +ₚ
  [0, 21/20] *ₚ C *ₚ derivative (derivative C) +ₚ
  [0, 7/60] *ₚ derivative C *ₚ derivative C

/-- N = DR for R = 1 + 47t/50 + 38t²/(125D). -/
def N : Poly := [1, 47/50] *ₚ D +ₚ [0, 0, 38/125]

/-- D²R' = N'D − ND'. -/
def dR : Poly := derivative N *ₚ D +ₚ scale (-1) (N *ₚ derivative D)

/-- Numerator identities after clearing the powers of D. Zero coefficients
at the end keep the lists on both sides at the same length. -/
theorem quotient_identities :
    (N *ₚ D +ₚ scale (-1) (shift dR)) = ((power D 2 +ₚ [0, 0, -38/125]) ++ [0]) ∧
    (derivative dR *ₚ D +ₚ scale (-2) (dR *ₚ derivative D)) = [76/125, 0, 0] := by
  decide +kernel

/-- Q = D³(R − tR' + (21/40)R' + (21/20)tR'').
Use R − tR' = 1 − 38t²/(125D²) and D³R'' = 76/125. -/
def Q : Poly :=
  power D 3 +ₚ [0, 0, -38/125] *ₚ D +ₚ scale (21/40) (D *ₚ dR) +ₚ
  [0, (21/20)*(76/125)]

/-- Data for S(t) = exp(t)P₀(t) + P₁(t). -/
structure Series where
  P₀ : Poly
  P₁ : Poly

def U : Series := ⟨M, scale (-A) (power C 3)⟩
def V : Series := ⟨scale (-1) Q, scale ((p+1)*A) (C *ₚ power D 2 *ₚ N)⟩

def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * fac i

/-- Multiply by the degree-ten Taylor polynomial for exp and retain
exactly the coefficients of degrees 0 through 10. -/
def T (s : Series) : Poly :=
  let e : Poly := (List.range 11).map fun i => 1 / (fac i : Rat)
  (e *ₚ s.P₀ +ₚ s.P₁).take 11

/-- Horner expansion in the falling factorial basis with first factor 11+y. -/
def falling (k : Rat) : Poly → Poly
  | [] => []
  | a :: as => [a] +ₚ [k, 1] *ₚ falling (k-1) as

def B (s : Series) : Poly := falling 11 s.P₀

/-- For a degree-n input, form ∑ aᵢ Gⁱ H^(n-i) by Horner expansion. -/
def transform (G H : Poly) : Poly → Poly
  | [] => []
  | a :: as => scale a (power H as.length) +ₚ G *ₚ transform G H as

def T₁ (s : Series) : Poly := transform [0, 1] [1, 1] (T s)
def T₂ (s : Series) : Poly := transform [1, 3] [1, 1] (T s)
def T₃ (s : Series) : Poly := transform [3, 1] [1] (T s)

/-- Both P₁ polynomials have degree at most six. Each comparison below
covers the constant term through the indicated top degree. -/
theorem sizes :
    [U.P₀, U.P₁, V.P₀, V.P₁].map List.length = [6, 7, 4, 7] ∧
    [B U, T₁ U, T₂ U, T₃ U, B V, T₁ V, T₂ V, T₃ V].map List.length =
      [6, 11, 11, 11, 4, 11, 11, 11] := by
  decide +kernel

/-- The coefficient of degree i is a minimum (including the constant term).
The table records the floor of this minimum after multiplication by 10^6. -/
def Minimum (cs : Poly) (i : Nat) (b : Rat) : Prop :=
  i < cs.length ∧ b ≤ 1000000 * coeff cs i ∧ 1000000 * coeff cs i < b+1 ∧
    ∀ c ∈ cs, coeff cs i ≤ c

def check (cs : Poly) (i : Nat) (b : Rat) : Bool :=
  decide (i < cs.length) && (decide (b ≤ 1000000 * coeff cs i) &&
    (decide (1000000 * coeff cs i < b+1) && cs.all (fun c => decide (coeff cs i ≤ c))))

theorem of_check {cs : Poly} {i : Nat} {b : Rat}
    (h : check cs i b = true) : Minimum cs i b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

theorem Minimum.lower_bound {cs : Poly} {i : Nat} {b : Rat}
    (h : Minimum cs i b) : ∀ c ∈ cs, b ≤ 1000000 * c := by
  intro c hc
  exact Rat.le_trans h.2.1
    (Rat.mul_le_mul_of_nonneg_left (h.2.2.2 c hc) (by decide +kernel))

theorem Minimum.positive {cs : Poly} {i : Nat} {b : Rat}
    (h : Minimum cs i b) (hb : 0 < b) : ∀ c ∈ cs, 0 < c := by
  intro c hc
  apply Rat.not_le.mp
  intro hle
  have hzero : 1000000 * c ≤ (1000000 : Rat) * 0 :=
    Rat.mul_le_mul_of_nonneg_left hle (by decide +kernel)
  rw [Rat.mul_zero] at hzero
  exact Rat.not_le.mpr hb (Rat.le_trans (h.lower_bound c hc) hzero)

theorem U_B : Minimum (B U) 5 840 := of_check (by decide +kernel)
theorem U_T₁ : Minimum (T₁ U) 0 3500 := of_check (by decide +kernel)
theorem U_T₂ : Minimum (T₂ U) 0 10195 := of_check (by decide +kernel)
theorem U_T₃ : Minimum (T₃ U) 10 3 := of_check (by decide +kernel)

theorem V_B : Minimum (B V) 3 35673 := of_check (by decide +kernel)
theorem V_T₁ : Minimum (T₁ V) 0 56055 := of_check (by decide +kernel)
theorem V_T₂ : Minimum (T₂ V) 0 99523 := of_check (by decide +kernel)
theorem V_T₃ : Minimum (T₃ V) 10 5 := of_check (by decide +kernel)

theorem table :
    Minimum (B U) 5 840 ∧ Minimum (T₁ U) 0 3500 ∧
    Minimum (T₂ U) 0 10195 ∧ Minimum (T₃ U) 10 3 ∧
    Minimum (B V) 3 35673 ∧ Minimum (T₁ V) 0 56055 ∧
    Minimum (T₂ V) 0 99523 ∧ Minimum (T₃ V) 10 5 :=
  ⟨U_B, U_T₁, U_T₂, U_T₃, V_B, V_T₁, V_T₂, V_T₃⟩

end StableHeat.AnalyticTable1222

#print axioms StableHeat.AnalyticTable1222.quotient_identities
#print axioms StableHeat.AnalyticTable1222.sizes
#print axioms StableHeat.AnalyticTable1222.table
#print axioms StableHeat.AnalyticTable1222.Minimum.positive
