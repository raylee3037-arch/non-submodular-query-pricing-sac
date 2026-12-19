import FiniteEntropy

/-!
Realization, not just a bound: join four independent finite sources.
The alphabet size may grow with the requested entropy.
-/
namespace Rise
noncomputable section
open Finset Real Tap
open scoped Classical

/-- Interpolate between the point mass at 0 and the uniform law. -/
def blendMass (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℝ :=
  (if i = 0 then 1-t else 0) + t/((n : ℝ)+1)

theorem blend_normalized (n : ℕ) (t : ℝ) : ∑ i, blendMass n t i = 1 := by
  simp [blendMass, sum_add_distrib, nsmul_eq_mul]
  field_simp
  ring

theorem uniform_entropy (n : ℕ) :
    ∑ i, negMulLog (blendMass n 1 i) = log ((n : ℝ)+1) := by
  simp [blendMass, negMulLog_def, nsmul_eq_mul, one_div, log_inv]
  field_simp

theorem realize_entropy {c : ℝ} (hc : 0 ≤ c) :
    ∃ (n : ℕ) (P : FiniteLaw (Fin (n+1))), obsH P id = c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp c)
  let H (t : ℝ) := ∑ i, negMulLog (blendMass n t i)
  have cont : Continuous H := by
    apply continuous_finsetSum
    intro i _
    apply continuous_negMulLog.comp
    by_cases hi : i = 0 <;> simp [blendMass, hi] <;> fun_prop
  have lo : H 0 ≤ c := by
    have hz : H 0 = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : i = 0 <;> simp [blendMass, hi]
    exact hz.le.trans hc
  have hi : c ≤ H 1 := by
    unfold H
    rw [uniform_entropy, le_log_iff_exp_le (by positivity)]
    linarith
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show c ∈ Set.Icc (H 0) (H 1) from ⟨lo,hi⟩)
  let P : FiniteLaw (Fin (n+1)) :=
    ⟨blendMass n t, fun i => add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl)
      (div_nonneg ht.1 (by positivity)), blend_normalized n t⟩
  refine ⟨n,P,?_⟩
  rw [entropy_sum]
  simpa [atomMass, P, H] using hval

theorem entropy_cover (T : Finset Tap) {c : ℝ} (hc : 0 ≤ c) : FiniteEntropy (covers T c) := by
  obtain ⟨n,P,hP⟩ := realize_entropy hc
  let X := fun (i : Tap) (w : Fin (n+1)) => if i ∈ T then some w else none
  refine ⟨Fin (n+1), Option (Fin (n+1)), inferInstance, P,X,inferInstance,?_⟩
  funext S
  unfold covers entropyBill
  split
  · rename_i h
    obtain ⟨i,hi,hs⟩ := h
    rw [← hP]
    apply entropy_same
    intro v w
    rw [observe_eq]
    constructor
    · intro e
      simp [show v = w from e]
    · intro h
      simpa [X,hi] using h i hs
  · rename_i h
    have same : obsH P (observe X S) = obsH P (fun _ => ()) := by
      apply entropy_same
      intro v w
      rw [observe_eq]
      refine iff_of_true ?_ rfl
      intro i his
      have hit : i ∉ T := fun hi => h ⟨i,hi,his⟩
      simp [X,hit]
    rw [same]
    simp [obsH, atomMass, P.total]

variable {Ω Ψ B C : Type} [Fintype Ω] [Fintype Ψ] (P : FiniteLaw Ω) (Q : FiniteLaw Ψ)

def independentLaw : FiniteLaw (Ω × Ψ) where
  weight u := P.weight u.1 * Q.weight u.2
  nonneg u := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Q.total, P.total]

theorem product_mass (X : Ω → B) (Y : Ψ → C) (b : B) (c : C) :
    atomMass (independentLaw P Q) (Prod.map X Y) (b,c) = atomMass P X b * atomMass Q Y c := by
  unfold atomMass
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : X v = b <;> by_cases k : Y w = c <;> simp [independentLaw, h, k]

theorem mass_total [Fintype B] (X : Ω → B) : ∑ b, atomMass P X b = 1 := by
  simpa [P.total] using mass_expect P X (fun _ => 1)

theorem product_entropy [Fintype B] [Fintype C] (X : Ω → B) (Y : Ψ → C) :
    obsH (independentLaw P Q) (Prod.map X Y) = obsH P X + obsH Q Y := by
  rw [entropy_sum, Fintype.sum_prod_type, entropy_sum, entropy_sum]
  simp only [product_mass, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    mass_total, one_mul]

theorem entropy_add {F G : Bill} (hF : FiniteEntropy F) (hG : FiniteEntropy G) :
    FiniteEntropy (F + G) := by
  obtain ⟨Ω,B,_,P,X,hB,rfl⟩ := hF
  obtain ⟨Ψ,C,_,Q,Y,hC,rfl⟩ := hG
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  refine ⟨Ω × Ψ, B × C, inferInstance, independentLaw P Q,
    fun i => Prod.map (X i) (Y i), inferInstance, ?_⟩
  funext S
  simp only [Pi.add_apply, entropyBill]
  rw [← product_entropy]
  apply entropy_same
  intro v w
  obtain ⟨v₁,v₂⟩ := v
  obtain ⟨w₁,w₂⟩ := w
  simp [observe_eq, forall_and]

/-- All four shared components use one joint finite experiment, for all eight sets. -/
theorem best_entropy {a p d Δ : ℝ} (hf : feasibleBill a p d Δ) :
    FiniteEntropy (bestBill a p d Δ) := by
  obtain ⟨hΔ,h,hp⟩ := hf
  obtain ⟨ha,hd⟩ := le_min_iff.mp h
  exact entropy_add (entropy_add (entropy_add (entropy_cover _ (by linarith))
    (entropy_cover _ (by linarith))) (entropy_cover _ (by linarith))) (entropy_cover _ (by linarith))

end
end Rise
