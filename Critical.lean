import Endpoint

/-!
The finite-width breakpoint for four passes. All expressions in this module
are scalar. Realizability and the price converse are separate arguments.
-/
namespace Rise
noncomputable section
open Filter Topology

def outFrac (s : ℝ) := 1/(2+2*s^2)
def retFrac (s : ℝ) := 1/4 - 3/2*s^2
def shiftCoeff (s : ℝ) := (16-12*s^2)/((1-6*s^2)*(1+2*s^2))
def critical (s : ℝ) := 5/4 + s^2 * shiftCoeff s
def gainFactor (s : ℝ) := retFrac s * (1-outFrac s)
def endDeficit (s h : ℝ) := gainFactor s * (critical s-h)

def twoHeight (s b : ℝ) := mixAt s .back (mixAt s .go 3 3) b
def threeHeight (s h b : ℝ) := mixAt s .go (twoHeight s b) h
def fourHeight (s h b c : ℝ) := mixAt s .back (threeHeight s h b) c

variable {s h b c : ℝ}

theorem portions (s : ℝ) :
    portion s .go = outFrac s ∧ portion s .back = retFrac s := by
  simp only [portion,edgeC,edgeB,outFrac,retFrac]
  have he : 0 < 2+2*s^2 := by positivity
  constructor
  · field_simp
    ring
  · ring

theorem frac_bounds (hs : Narrow s) :
    49/100 ≤ outFrac s ∧ outFrac s ≤ 1/2 ∧ 6/25 ≤ retFrac s ∧ retFrac s ≤ 1/4 := by
  have he : 0 < 2+2*s^2 := by positivity
  unfold outFrac retFrac
  rw [le_div_iff₀ he, div_le_iff₀ he]
  exact ⟨by linarith [small_square hs],by linarith [small_square hs],
    by linarith [small_square hs],by linarith [small_square hs]⟩

theorem gain_bounds (hs : Narrow s) : 3/25 ≤ gainFactor s ∧ gainFactor s ≤ 13/100 := by
  obtain ⟨hu,hu',hv,hv'⟩ := frac_bounds hs
  unfold gainFactor
  constructor
  · nlinarith [mul_le_mul hv (show 1/2 ≤ 1-outFrac s by linarith) (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul hv' (show 1-outFrac s ≤ 51/100 by linarith) (by linarith) (by norm_num)]

theorem shift_bounds (hs : Narrow s) : 16 < shiftCoeff s ∧ shiftCoeff s < 17 := by
  obtain ⟨hp,he⟩ := small_square hs
  have hd : 0 < (1-6*s^2)*(1+2*s^2) := mul_pos (by linarith) (by positivity)
  unfold shiftCoeff
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left he hp.le,sq_nonneg (s^2)]

theorem critical_bounds (hs : Narrow s) : 5/4 < critical s ∧ critical s < 4/3 := by
  obtain ⟨hl,hu⟩ := shift_bounds hs
  obtain ⟨hp,he⟩ := small_square hs
  unfold critical
  constructor <;> nlinarith

theorem critical_solves (hs : Narrow s) :
    retFrac s * (outFrac s * (3*retFrac s) + (1-outFrac s)*critical s) = 1/4 := by
  have hd : 0 < 1-6*s^2 := by linarith [(small_square hs).2]
  have hp : 0 < 1+2*s^2 := by positivity
  have he : 0 < 2+2*s^2 := by positivity
  have hk : (1-6*s^2)*(1+2*s^2)*shiftCoeff s = 16-12*s^2 :=
    mul_div_cancel₀ _ (mul_pos hd hp).ne'
  apply mul_right_cancel₀ he.ne'
  unfold retFrac outFrac critical
  have htmp : (1:ℝ)/(2+2*s^2)*(2+2*s^2) = 1 := div_mul_cancel₀ _ he.ne'
  linear_combination (s^2/4)*hk +
    ((1/4-3/2*s^2)*(3*(1/4-3/2*s^2)-(5/4+s^2*shiftCoeff s)))*htmp

theorem two_height (s b : ℝ) : twoHeight s b = 3*retFrac s+(1-retFrac s)*b := by
  simp only [twoHeight, mixAt, (portions s).2]
  ring

theorem three_height (s h b : ℝ) :
    threeHeight s h b = outFrac s*(twoHeight s b)+(1-outFrac s)*h := by
  rw [threeHeight,mixAt,(portions s).1]

theorem height_identity (hs : Narrow s) (h b c : ℝ) :
    fourHeight s h b c = 1/4-endDeficit s h + retFrac s*outFrac s*(1-retFrac s)*b +
      (1-retFrac s)*c := by
  rw [fourHeight,mixAt,(portions s).2,three_height,two_height,← critical_solves hs]
  unfold endDeficit gainFactor
  ring

theorem height_iff (hs : Narrow s) :
    fourHeight s h 0 0 < 1/4 ↔ h < critical s := by
  have hp : 0 < gainFactor s := by linarith [(gain_bounds hs).1]
  simp only [height_identity hs, mul_zero, add_zero,endDeficit,sub_lt_self_iff,
    mul_pos_iff_of_pos_left hp,sub_pos]

theorem threshold_expansion :
    Tendsto (fun s : ℝ => (critical s-5/4)/s^2) (𝓝[>] 0) (𝓝 16) := by
  have hh : ContinuousAt shiftCoeff 0 := by
    unfold shiftCoeff
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht : Tendsto shiftCoeff (𝓝[>] 0) (𝓝 16) := by
    rw [← show shiftCoeff 0 = 16 by norm_num [shiftCoeff]]
    exact hh.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [critical,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')]

theorem threshold_limit : Tendsto critical (𝓝[>] 0) (𝓝 (5/4)) := by
  have hh : ContinuousAt critical 0 := by
    unfold critical shiftCoeff
    fun_prop (disch := norm_num)
  rw [← show critical 0 = 5/4 by norm_num [critical]]
  exact hh.continuousWithinAt

def wFiveScale : ℝ := 1/2^40

theorem critical_examples :
    critical (1/16) = 84709/64500 ∧
    critical (1/128) = 335724517/268369908 ∧
    critical wFiveScale =
      1826877046663628647754619339079369535490837446629 /
      1461501637330902918203679997013004561139233718260 := by
  norm_num [wFiveScale,critical,shiftCoeff]

theorem wFive_location :
    1323/10^26 < critical wFiveScale - 5/4 ∧ critical wFiveScale - 5/4 < 1324/10^26 := by
  rw [critical_examples.2.2]
  norm_num

end
end Rise
