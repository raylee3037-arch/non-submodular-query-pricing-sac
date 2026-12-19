import Combined

/-!
The one-gate example. The output is a fragment, not the raw truth table.
Units are natural logarithms. The error bound is uniform in the SAC model.
-/
namespace Rise
noncomputable section
open Real Tap Filter Topology

def Narrow (s : ℝ) := 0 < s ∧ s ≤ 1/16

theorem small_square {s : ℝ} (hs : Narrow s) : 0 < s^2 ∧ s^2 ≤ 1/256 :=
  ⟨pow_pos hs.1 2, by nlinarith [hs.1,hs.2]⟩

theorem log2_range : (1:ℝ)/2 < log 2 ∧ log 2 < 1 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- SAC §14.1 allows an upper bound on the oscillation over all shares. -/
theorem oscillation_bound {x y b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x - y ≤ b * y) : log (x/y) ≤ b := by
  apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

theorem sigma_band {t r m e : ℝ} (he : 0 ≤ e)
    (hm : 1/8 ≤ m) (hn : m ≤ 7/8) (hsmall : e ≤ 1/16)
    (ht : m - e ≤ t ∧ t ≤ m + e) (hr : m - e ≤ r ∧ r ≤ m + e) :
    log (t/r) ≤ 32*e ∧ log ((1-t)/(1-r)) ≤ 32*e := by
  have ht₀ : 1/16 ≤ t := by linarith
  have hr₀ : 1/16 ≤ r := by linarith
  have ht₁ : 1/16 ≤ 1-t := by linarith
  have hr₁ : 1/16 ≤ 1-r := by linarith
  constructor
  · apply oscillation_bound (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hr₀ he]
  · apply oscillation_bound (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hr₁ he]

theorem single_legal {s : ℝ} (hs : Narrow s) : Legal (fwd s) := by
  have he := small_square hs
  have hc : 2*s^3 < s := by nlinarith [mul_le_mul_of_nonneg_left he.2 hs.1.le, hs.1]
  unfold Legal fwd
  dsimp
  refine ⟨pow_pos hs.1 _, by linarith, ?_, by ring, by linarith, by linarith, Or.inl ?_⟩
  · rw [abs_of_neg (by linarith [hs.1])]
    ring
  · constructor <;> linarith

theorem single_sigma {s : ℝ} (hs : Narrow s) :
    EveryShare (fwd s) (fun t => EveryShare (fwd s) (fun r =>
      log (t/r) ≤ 32*s^2 ∧ log ((1-t)/(1-r)) ≤ 32*s^2)) := by
  intro t x y htt ht' hx hy hz r l k hr hr' hl hk hb
  have h₁ := share_bounds (fwd s) t x y htt ht' hx hy hz
  have h₂ := share_bounds (fwd s) r l k hr hr' hl hk hb
  dsimp [fwd] at h₁ h₂
  apply sigma_band (m := 1/2) (sq_nonneg s) (by norm_num) (by norm_num)
    (by linarith [(small_square hs).2]) <;> constructor <;> linarith

/-- A zero-floor gate at (-s,+s;0), in the rescaled binary system.
The fields are the single application of §6.10, §6.19 and §14.3. -/
structure OneGate (s : ℝ) where
  cost : ℝ → ℝ → ℝ → ℝ
  propagate : ∀ a b t, Legal (fwd s) → Pass (fwd s) a b t → cost a b t = 0
  field : ∀ t σ, Legal (fwd s) → 0 < t →
    (∀ x y, band (-s) (s^3) x → band s (s^3) y → band 0 (s^3) (1/2*x+(1-1/2)*y)) →
    EveryShare (fwd s) (fun l => EveryShare (fwd s) (fun r =>
      log (l/r) ≤ σ ∧ log ((1-l)/(1-r)) ≤ σ)) →
    t * ((1/2) / mass (-s) (s^3) + (1-1/2) / mass s (s^3))⁻¹ * max (log 2 - σ) 0
      ≤ cost 0 0 t ∧ cost 0 0 t ≤ t * mass 0 (s^3) * log 2

variable {s : ℝ}

/-- Read the two independent inputs first, then any remaining output tap.
The old item is the output at 1/2-s², the query is the second input at 1. -/
def singleBill (G : OneGate s) (S : Finset Tap) : ℝ :=
  let a : ℝ := if extra ∈ S then 1 else 0
  let b : ℝ := if target ∈ S then 1 else 0
  a * (mass (-s) (s^3)*log 2) + b * unitK s +
    if held ∈ S then G.cost a b (leftMin s) else 0

def oneJump (G : OneGate s) := G.cost 0 0 (leftMin s)

theorem single_table (hs : Narrow s) (G : OneGate s) :
    singleBill G = tariff (unitK s) (unitK s) (oneJump G) := by
  have hg := single_legal hs
  have h₁ := G.propagate 1 0 (leftMin s) hg (pass_left (by norm_num) (by
    simp only [fwd, leftMin]; linarith))
  have h₂ := G.propagate 0 1 (leftMin s) hg (pass_right (by norm_num) (by
    simp only [fwd, leftMin]; linarith))
  have h₃ := G.propagate 1 1 (leftMin s) hg (pass_left le_rfl (by
    simp only [leftMin]; nlinarith [sq_nonneg s]))
  funext S
  by_cases ha : extra ∈ S <;> by_cases hb : target ∈ S <;> by_cases hc : held ∈ S <;>
    simp [singleBill, ha,hb,hc,tariff,oneJump,(unit_bounds hs.1).2.2,h₁,h₂,h₃]

theorem small_inv {s : ℝ} (hs : Narrow s) :
    invMass (|s|+s^3) ≤ 1 + 8*s^2 := by
  rw [abs_of_pos hs.1]
  have hp := hs.1
  have hu : s + s^3 ≤ 2*s := by nlinarith [mul_le_mul_of_nonneg_left (small_square hs).2 hp.le]
  refine (inv_increases (y := 2*s) (by rw [abs_of_nonneg (by positivity : 0 ≤ s + s^3)]; exact hu)).trans
    ((mass_bound _).trans ?_)
  unfold upperMassFactor
  nlinarith [mul_le_mul_of_nonneg_left (small_square hs).2 (sq_nonneg s), sq_nonneg s]

theorem one_gate_bounds (hs : Narrow s) (G : OneGate s) :
    (1/2 - 33*s^2) * unitK s ≤ oneJump G ∧ oneJump G ≤ (1/2+4*s^2)*unitK s := by
  have ht : 0 < leftMin s := by unfold leftMin; linarith [(small_square hs).2]
  have hm := mass_positive (c := s) (pow_pos hs.1 3)
  have hr := G.field _ _ (single_legal hs) ht
    (fun _ _ => gate_cover (single_legal hs)) (single_sigma hs)
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have he : ((1/2) / mass (-s) (s^3) + (1-1/2) / mass s (s^3))⁻¹ = mass s (s^3) := by
    rw [mass_reflect, ← add_div]
    norm_num
  rw [he] at hr
  constructor
  · refine le_trans ?_ hr.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_pos ht hm).le)
    unfold unitK
    simp only [leftMin]
    have aux : (1/2-33*s^2)*log 2 ≤ (1/2-s^2)*(log 2-32*s^2) := by
      nlinarith [mul_le_mul_of_nonneg_left log2_range.1.le (sq_nonneg s), sq_nonneg (s^2)]
    linarith only [mul_le_mul_of_nonneg_left aux hm.le]
  · refine hr.2.trans ?_
    have hb : s^3 ≤ (1+8*s^2)*mass s (s^3) := by
      have b := (div_le_iff₀ (invMass_positive _)).mp
        (mass_bounds (c := s) (pow_pos hs.1 3)).1
      linarith only [b,mul_le_mul_of_nonneg_right (small_inv hs) hm.le]
    have hu : leftMin s * mass 0 (s^3) ≤ (1/2+4*s^2)*mass s (s^3) := by
      have h := mul_le_mul_of_nonneg_left (mass_bounds (c := 0) (pow_pos hs.1 3)).2 ht.le
      unfold leftMin at *
      linarith only [hb,h,mul_nonneg (sq_nonneg s) (pow_pos hs.1 3).le]
    rw [unitK, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu hl.le

theorem single_gate (hs : Narrow s) (G : OneGate s) :
    Result (singleBill G) (unitK s) (unitK s) (oneJump G) (unitK s/3) := by
  have hk := (unit_bounds hs.1).1
  apply conclude _ (by positivity)
  · have h : (1:ℝ)/3 < 1/2-33*s^2 := by linarith [(small_square hs).2]
    linarith only [mul_lt_mul_of_pos_right h hk, (one_gate_bounds hs G).1]
  · rw [single_table hs G]
    exact tariff_inputs _ _ _

theorem single_gate_half (jump : ℝ → ℝ)
    (hj : ∀ s, Narrow s → ∃ G : OneGate s, jump s = oneJump G) :
    Tendsto (fun s => jump s / unitK s) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have hl : Tendsto (fun s : ℝ => 1/2 - 33*s^2) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun s : ℝ => (1:ℝ)/2-33*s^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi (0:ℝ))
  have hu : Tendsto (fun s : ℝ => 1/2 + 4*s^2) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun s : ℝ => (1:ℝ)/2+4*s^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi (0:ℝ))
  have hs : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Narrow s :=
    (show ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hs] with s h
    obtain ⟨G,hg⟩ := hj s h
    rw [hg, le_div_iff₀ (unit_bounds h.1).1]
    exact (one_gate_bounds h G).1
  · filter_upwards [hs] with s h
    obtain ⟨G,hg⟩ := hj s h
    rw [hg, div_le_iff₀ (unit_bounds h.1).1]
    exact (one_gate_bounds h G).2

end
end Rise
