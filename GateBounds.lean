import Marginal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
The comparisons are expressed per unit of angular half-width s³.
This module proves the numerical inequalities. It uses no measured decimal
output from the Python experiments. The comparison with the actual cone cost
is a separate, explicit hypothesis in Experiments.lean.
-/
namespace Rise
noncomputable section
open Real

/-- G1. Ordered sector centres l, o, r and common half-width w. -/
def amplitude (l o r w : ℝ) : ℝ :=
  let a := l - w
  let b := l + w
  let c := o - w
  let d := o + w
  let e := r - w
  let f := r + w
  max ((f-c)*(e-a)/((e-d)*(f-a))) ((d-a)*(f-b)/((c-b)*(f-a)))

def invMass (x : ℝ) := (1 + x^2) * √(1 + x^2)
def upperMassFactor (x : ℝ) := (1 + x^2) * (1 + x^2/2)

/-- Harmonic lower bound including the loss in the log window.
x and y are the maximum absolute endpoints of the two input sectors. -/
def refUnit (r m x y : ℝ) :=
  (log 2 - log r) / (m * invMass x + (1 - m) * invMass y)

theorem mass_bound (x : ℝ) : invMass x ≤ upperMassFactor x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : 0 ≤ 1 + x^2 := by positivity
  have hs := Real.sq_sqrt hx
  have hq := sq_nonneg (√(1 + x^2) - 1)
  nlinarith only [hs, hq]

theorem unit_bound {r m x y b : ℝ} (hr : 0 < r) (hm : 0 < m) (hn : m < 1)
    (hb : 0 ≤ b)
    (h : b * (m * upperMassFactor x + (1-m) * upperMassFactor y)
        ≤ 0.6931471803 - (r - 1)) :
    b < refUnit r m x y := by
  have hn' := sub_pos.mpr hn
  have hp : 0 < m * invMass x + (1-m) * invMass y := by
    unfold invMass
    positivity
  apply (lt_div_iff₀ hp).mpr
  have hden := add_le_add (mul_le_mul_of_nonneg_left (mass_bound x) hm.le)
    (mul_le_mul_of_nonneg_left (mass_bound y) hn'.le)
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hden hb).trans h) ?_
  linarith only [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos hr]

def outward (s : ℝ) :=
  refUnit (amplitude (-s) 0 s (s^3)) (1/2) (s+s^3) (s+s^3)
def returning (s β : ℝ) :=
  refUnit (amplitude (-(s/(1-β))) (-s) 0 (s^3)) β (s^3) (s/(1-β)+s^3)

theorem q_out : 0.6772 < outward (1/16) := by
  apply unit_bound <;> norm_num [amplitude, max_def, upperMassFactor]

theorem q_back : 0.646 < returning (1/16) (1/4) := by
  apply unit_bound <;> norm_num [amplitude, max_def, upperMassFactor]

theorem q_back_alt : 0.646 < returning (1/16) (19/64) := by
  apply unit_bound <;> norm_num [amplitude, max_def, upperMassFactor]

theorem ac_out : 0.69290060 < outward (1/128) := by
  apply unit_bound <;> norm_num [amplitude, max_def, upperMassFactor]

theorem ac_back : 0.69242156 < returning (1/128) (1/4) := by
  apply unit_bound <;> norm_num [amplitude, max_def, upperMassFactor]

/-- Minimum first-input shares for the outward and return gates. -/
def leftMin (s : ℝ) := 1/2 - s^2
def backMin (s β : ℝ) := β - 2*(1-β)*s^2

def qHeight (β : ℝ) := (1/4) * leftMin (1/16) * backMin (1/16) β
def qRef (β : ℝ) :=
  qHeight β * returning (1/16) β -
    (qHeight β / backMin (1/16) β) * (log 2 - outward (1/16))

theorem q_heights : qHeight (1/4) = 15875/524288 ∧
    qHeight (19/64) = 303149/8388608 := by
  norm_num [qHeight, leftMin, backMin]

theorem q_ref_bound {β : ℝ} (hb : β = 1/4 ∨ β = 19/64) :
    0.0253 * log 2 < qRef β := by
  have h₁ := q_out
  have h₂ : 0.646 < returning (1/16) β := by
    rcases hb with rfl | rfl
    · exact q_back
    · exact q_back_alt
  have hu := Real.log_two_lt_d9
  rcases hb with rfl | rfl <;>
    unfold qRef qHeight leftMin backMin <;> linarith only [h₁, h₂, hu]

/- AC3 at s = 1/128. The height of the auxiliary W input is the boundary
   choice in Z2 for n = 2. It is used only in the independent comparison. -/
def u : ℝ := leftMin (1/128)
def v : ℝ := backMin (1/128) (1/4)
def vHigh : ℝ := 1/2 - v
def g : ℝ := u * v
def liftHeight : ℝ := (3 - 3 * (1-u)*v) / g
def side : ℝ := (1/4 - 6*g^2 - 5/8*g) / (1 - vHigh)

-- Forward guaranteed heights, common-point upper heights and reverse demands.
def cap₂ := side + v * (3-side)
def cap₃ := 5/8 + u * (cap₂-5/8)
def peak₂ := side + vHigh * (3-side)
def peak₃ := 5/8 + (1-u) * (cap₂-5/8)
def peak₄ := vHigh * cap₃
def want₃ := (1/4) / v
def want₂ := 5/8 + (want₃-5/8) / u
def want₁ := side + (want₂-side) / v

theorem ac_heights :
    liftHeight = 1409335305/67076099 ∧
    side = 3759228611395575/36024398972452864 ∧
    6*g^2 + (5/8)*g + (1-vHigh)*side = 1/4 ∧
    0 < side ∧ side < 3 ∧ 5/8 < cap₂ ∧
    3 < want₁ ∧ peak₂ < want₂ ∧ peak₃ < want₃ ∧ peak₄ < 1/4 ∧
    side + v*(want₁-side) = want₂ ∧ 5/8 + u*(want₂-5/8) = want₃ ∧
    v*want₃ = 1/4 := by
  norm_num [liftHeight, want₁, want₂, want₃, peak₄, peak₃, peak₂, cap₃, cap₂,
    side, vHigh, g, u, v, leftMin, backMin]

/-- U4 in the whole-period regime. Each previous deficit is charged once. -/
def chain (B₁ B₂ V : ℝ) : ℝ :=
  let L₁ := (want₁ - 3) * B₁
  let L₂ := (want₂ - peak₂) * B₂ - ((want₁ - 3) * V - L₁)
  let L₃ := (want₃ - peak₃) * B₁ - ((want₂ - cap₂) * V - L₂)
  (1/4 - peak₄) * B₂ - ((want₃ - cap₃) * V - L₃)

def acRef := chain (outward (1/128)) (returning (1/128) (1/4)) (log 2)

set_option maxHeartbeats 800000 in
theorem ac_ref_bound : 2 * 0.033117 * log 2 < acRef := by
  unfold acRef
  norm_num [chain, want₁, want₂, want₃, peak₄, peak₃, peak₂, cap₃, cap₂,
    side, vHigh, g, u, v, leftMin, backMin]
  linarith only [ac_out, ac_back, Real.log_two_lt_d9]

end
end Rise
