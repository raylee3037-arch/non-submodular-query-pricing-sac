import GateBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-! Sector checks for the two actual gates. The measure is the density in SAC §14. -/
namespace Rise
noncomputable section
open Real MeasureTheory

def density (x : ℝ) := 1 / (2 * invMass x)
def mass (c w : ℝ) := ∫ x in (c-w)..(c+w), density x

theorem invMass_positive (x : ℝ) : 0 < invMass x := by
  unfold invMass
  positivity

theorem inv_increases {x y : ℝ} (h : |x| ≤ y) : invMass x ≤ invMass y := by
  have hx : x^2 ≤ y^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) h 2
  have he := add_le_add_right hx (1:ℝ)
  exact mul_le_mul he (Real.sqrt_le_sqrt he) (by positivity) (by positivity)

theorem mass_bounds {c w : ℝ} (hw : 0 < w) :
    w / invMass (|c| + w) ≤ mass c w ∧ mass c w ≤ w := by
  have hc : Continuous density := by
    unfold density
    exact continuous_const.div (continuous_const.mul (by unfold invMass; fun_prop))
      (fun x => (mul_pos (by norm_num) (invMass_positive x)).ne')
  have hi : IntervalIntegrable density volume (c-w) (c+w) := hc.intervalIntegrable _ _
  have hab : c-w ≤ c+w := by linarith
  constructor
  · have hm : (∫ _ in (c-w)..(c+w), density (|c| + w)) ≤ mass c w := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
      intro x hx
      have hx' : |x| ≤ |c| + w := by
        obtain ⟨l,r⟩ := hx
        exact abs_le.mpr ⟨by linarith [neg_le_abs c], by linarith [le_abs_self c]⟩
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (invMass_positive x))
        (mul_le_mul_of_nonneg_left (inv_increases hx') (by norm_num))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    refine le_trans (le_of_eq ?_) hm
    unfold density
    ring
  · have hm : mass c w ≤ ∫ _ in (c-w)..(c+w), (1:ℝ)/2 := by
      apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      intro x _
      have hx := inv_increases (show |(0:ℝ)| ≤ |x| by simp)
      simp [invMass] at hx
      change 1 / (2 * invMass x) ≤ 1 / 2
      apply one_div_le_one_div_of_le (by norm_num)
      unfold invMass
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith

theorem mass_positive {c w : ℝ} (hw : 0 < w) : 0 < mass c w :=
  lt_of_lt_of_le (div_pos hw (invMass_positive _)) (mass_bounds hw).1

theorem mass_reflect (c w : ℝ) : mass (-c) w = mass c w := by
  have h := intervalIntegral.integral_comp_neg (a := c-w) (b := c+w) density
  have he : (fun x => density (-x)) = density := by
    funext x
    simp [density, invMass]
  rw [he, show -(c+w) = -c-w by ring, show -(c-w) = -c+w by ring] at h
  exact h.symm

/-- The exact coefficient on the lower side of SAC 14.3 with σ = log r. -/
def harmonicRate (x y m w r : ℝ) :=
  (m / mass x w + (1-m) / mass y w)⁻¹ * max (log 2 - log r) 0

theorem harmonic_estimate {x y m w r : ℝ} (hw : 0 < w) (hm : 0 < m) (hn : m < 1) :
    w * refUnit r m (|x|+w) (|y|+w) ≤ harmonicRate x y m w r := by
  have hm' := sub_pos.mpr hn
  have hx := mass_positive (c := x) hw
  have hy := mass_positive (c := y) hw
  let D := m * invMass (|x|+w) + (1-m) * invMass (|y|+w)
  let H := m / mass x w + (1-m) / mass y w
  have hd : 0 < D := add_pos (mul_pos hm (invMass_positive _)) (mul_pos hm' (invMass_positive _))
  have hh : 0 < H := by unfold H; positivity
  have aux (c : ℝ) : w / mass c w ≤ invMass (|c|+w) := by
    rw [div_le_iff₀ (mass_positive hw), mul_comm]
    exact (div_le_iff₀ (invMass_positive _)).mp (mass_bounds hw).1
  have hdh : w * H ≤ D := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (aux x) hm.le)
      (mul_le_mul_of_nonneg_left (aux y) hm'.le)
    unfold H D
    convert h using 1
    ring
  have hc : w / D ≤ H⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hd hh, one_mul]
    exact hdh
  calc
    _ = (w/D) * (log 2 - log r) := by unfold refUnit D; ring
    _ ≤ (w/D) * max (log 2 - log r) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hw.le hd.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (le_max_right _ _)

/-- The coordinate t=(u-y)/(x-y) puts the two input centres at 1 and 0.
e is the common angular half-width in this coordinate. -/
structure SectorGate where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  m : ℝ
  e : ℝ

def fwd (s : ℝ) : SectorGate := ⟨-s, s, 0, s^3, 1/2, s^2/2⟩
def bwd (s β : ℝ) : SectorGate := ⟨0, -(s/(1-β)), -s, s^3, β, (1-β)*s^2⟩

def Legal (G : SectorGate) : Prop :=
  0 < G.w ∧ 0 < G.e ∧ G.e * |G.x-G.y| = G.w ∧
  G.m*G.x + (1-G.m)*G.y = G.z ∧ 2*G.e < G.m ∧ G.m < 1-2*G.e ∧
  ((G.x + G.w < G.z - G.w ∧ G.z + G.w < G.y - G.w) ∨
   (G.y + G.w < G.z - G.w ∧ G.z + G.w < G.x - G.w))

def Layout (s β : ℝ) : Prop :=
  0 < s ∧ 0 < β ∧ β < 1 ∧ Legal (fwd s) ∧ Legal (bwd s β)

theorem layoutQ {β : ℝ} (h : β = 1/4 ∨ β = 19/64) : Layout (1/16) β := by
  rcases h with rfl | rfl <;> norm_num [Layout, Legal, fwd, bwd]

theorem layoutAC : Layout (1/128) (1/4) := by
  norm_num [Layout, Legal, fwd, bwd]

def band (c e x : ℝ) := c - e ≤ x ∧ x ≤ c + e

theorem gate_cover {G : SectorGate} (h : Legal G) {x y : ℝ}
    (hx : band G.x G.w x) (hy : band G.y G.w y) :
    band G.z G.w (G.m*x + (1-G.m)*y) := by
  obtain ⟨_,he,_,hz,hl,hu,_⟩ := h
  have hm : 0 ≤ G.m := by linarith
  have hn : 0 ≤ 1-G.m := by linarith
  constructor
  · linarith only [hz, mul_le_mul_of_nonneg_left hx.1 hm, mul_le_mul_of_nonneg_left hy.1 hn]
  · linarith only [hz, mul_le_mul_of_nonneg_left hx.2 hm, mul_le_mul_of_nonneg_left hy.2 hn]

def EveryShare (G : SectorGate) (P : ℝ → Prop) : Prop :=
  ∀ t x y : ℝ, 0 ≤ t → t ≤ 1 → band 1 G.e x → band 0 G.e y →
    band G.m G.e (t*x+(1-t)*y) → P t

theorem share_bounds (G : SectorGate) :
    EveryShare G (fun t => G.m-2*G.e ≤ t ∧ t ≤ G.m+2*G.e) := by
  intro t x y ht ht' hx hy hz
  have ht'' := sub_nonneg.mpr ht'
  constructor
  · linarith only [hz.1, mul_le_mul_of_nonneg_left hx.2 ht, mul_le_mul_of_nonneg_left hy.2 ht'']
  · linarith only [hz.2, mul_le_mul_of_nonneg_left hx.1 ht, mul_le_mul_of_nonneg_left hy.1 ht'']

def Pass (G : SectorGate) (a b c : ℝ) :=
  EveryShare G (fun t => c ≤ t*a + (1-t)*b)

theorem pass_left {G : SectorGate} {a b c : ℝ} (hab : b ≤ a)
    (hc : c ≤ b + (G.m-2*G.e)*(a-b)) : Pass G a b c := by
  intro t x y ht ht' hx hy hz
  have hb := (share_bounds G t x y ht ht' hx hy hz).1
  linarith only [hc, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hab)]

theorem pass_right {G : SectorGate} {a b c : ℝ} (hab : a ≤ b)
    (hc : c ≤ b + (G.m+2*G.e)*(a-b)) : Pass G a b c := by
  intro t x y ht ht' hx hy hz
  have hb := (share_bounds G t x y ht ht' hx hy hz).2
  linarith only [hc, mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr hab)]

/-- One affine point simultaneously dominates both original taps, and the
output is below p throughout the output sector. -/
def CommonPoint (G : SectorGate) (a b p : ℝ) : Prop :=
  ∃ slope base : ℝ,
    (∀ x, band 1 G.e x → a ≤ base + slope*x) ∧
    (∀ y, band 0 G.e y → b ≤ base + slope*y) ∧
    (∀ z, band G.m G.e z → base + slope*z ≤ p)

theorem common_point {G : SectorGate} {a b p : ℝ} (hab : b ≤ a)
    (hp : b + (G.m + 2*G.e)*(a-b) ≤ p) : CommonPoint G a b p := by
  refine ⟨a-b, b + (a-b)*G.e, ?_, ?_, ?_⟩
  · intro x hx
    linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hab)]
  · intro y hy
    linarith only [mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr hab)]
  · intro z hz
    linarith only [hp, mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hab)]

end
end Rise
