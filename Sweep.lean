import Mesh

/-!
Combine finite rows. A request at a point of the left input is bounded
by copies of a request on the gate output, plus a tunably small error.
-/
namespace Rise
noncomputable section
open Real

variable {s η ρ κ M : ℝ} {d : Way} {g t : Beam} {r : ℝ}
variable {P O : Ledger s}

structure Clearance (s : ℝ) (d : Way) (r : ℝ) (g t : Beam) (ρ κ M floor : ℝ) : Prop where
  bottom : ∀ u x, inside s u → inside s x → ramp (edgeB s d) g M κ u x ≤ floor
  side : ∀ u a y, inside s u → 0 ≤ a → a ≤ M →
    band (edgeY s d ρ) ρ y → r ≤ ramp (edgeB s d) g a κ u y
  top : ∀ u a z, inside s u → 0 ≤ a → a ≤ M →
    band (edgeC s-ρ) ρ z → ramp (edgeB s d) g a κ u z ≤ t (edgeC s-z)

theorem list_gain (P : Ledger s) (L : List Beam) (W : List Beam) (c : ℝ)
    (h : ∀ f ∈ W, ∀ U, (∀ a ∈ L, a ∈ U) → P.charge (f::U) ≤ P.charge U + c) :
    P.charge W ≤ P.charge L + W.length*c := by
  have hi : P.charge (W ++ L) ≤ P.charge L + W.length*c := by
    induction W with
    | nil => simp
    | cons f W ih =>
      have h₁ := h f (by simp) (W ++ L) (fun _ ha => List.mem_append.mpr (Or.inr ha))
      have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem f ha))
      simp only [List.cons_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  exact (P.mono W _ (fun _ hw => List.mem_append.mpr (Or.inl hw))).trans hi

variable (A : Mesh s η ρ κ M)

theorem sweep_row (E : Link P O d r) (hs : Narrow s) (hc : Clearance s d r g t ρ κ M P.baseLevel)
    (hk : 0 < κ) (j : ℕ) (hj : j+1 ≤ A.n) :
    P.charge (rowList A d g (j+1)) ≤ P.charge (rowList A d g j) +
      ((A.N:ℝ)+1) * (O.charge [t] + 96*η*(3*A.δ)*(s*A.D)*log 2) := by
  have he : ((rowList A d g (j+1)).length:ℝ) = (A.N:ℝ)+1 := by simp [rowList]
  rw [← he]
  apply list_gain
  intro f hf U hU
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hnode := node_in A hi'
  have h₁ : 0 ≤ M-((j+1:ℕ):ℝ)*A.δ :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) A.step.le).trans_eq A.rise)
  have h₂ : M-((j+1:ℕ):ℝ)*A.δ ≤ M :=
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) A.step.le)
  apply local_increment E hs (tile_fine A i) (mul_pos (by norm_num) A.step)
    t (row_covers A d g hs hk j hi' hU)
  · exact fun y hy => hc.side _ _ y hnode h₁ h₂ hy
  · intro z hz
    have hw := (patch_width d (tile A i) hs).2.1
    have hsmall : (tile A i).w d ≤ ρ := hw
    change band (edgeC s-ρ) _ _ at hz
    exact hc.top _ _ _ hnode h₁ h₂ ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem sweep_raw (E : Link P O d r) (hs : Narrow s) (hc : Clearance s d r g t ρ κ M P.baseLevel)
    (hk : 0 < κ) :
    P.charge [g] ≤ (A.n:ℝ) * (((A.N:ℝ)+1) *
      (O.charge [t] + 96*η*(3*A.δ)*(s*A.D)*log 2)) := by
  have hzero : P.charge (rowList A d g 0) = 0 := by
    apply P.free
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    apply P.weaken _ _ P.floor
    intro x hx
    simp only [stroke,Nat.cast_zero,zero_mul,sub_zero,level_eval]
    exact hc.bottom _ _ (node_in A (Nat.le_of_lt_succ (List.mem_range.mp hi))) hx
  have hlast : stroke A d g A.n 0 = g := by
    simp [stroke, A.rise, Mesh.node, ramp]
  have hi (j : ℕ) (hj : j ≤ A.n) :
      P.charge (rowList A d g j) ≤ (j:ℝ) * (((A.N:ℝ)+1) *
        (O.charge [t] + 96*η*(3*A.δ)*(s*A.D)*log 2)) := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      have h₁ := ih (by omega)
      have h₂ := sweep_row A E hs hc hk j hj
      rw [Nat.cast_succ]
      linarith only [h₁,h₂]
  refine (P.mono _ _ ?_).trans (hi A.n le_rfl)
  intro a ha
  have h := in_row A d g (j := A.n) (Nat.zero_le _)
  rw [hlast] at h
  rw [List.mem_singleton.mp ha]
  exact h

def budget (s M : ℝ) := 576*M*s*spanS s*log 2

theorem sweep_bound (E : Link P O d r) (hs : Narrow s) (hc : Clearance s d r g t ρ κ M P.baseLevel)
    (hk : 0 < κ) (hm : 0 < M) :
    P.charge [g] ≤ (A.n:ℝ)*((A.N:ℝ)+1)*O.charge [t] + η*budget s M := by
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have h₀ : ((A.N:ℝ)+1)*A.D ≤ 2*spanS s := by linarith only [A.width,A.two,A.pos]
  have he :
      (A.n:ℝ) * (((A.N:ℝ)+1)*(O.charge [t]+96*η*(3*A.δ)*(s*A.D)*log 2)) =
      (A.n:ℝ)*((A.N:ℝ)+1)*O.charge [t]+
        288*((A.n:ℝ)*A.δ)*η*s*log 2*(((A.N:ℝ)+1)*A.D) := by ring
  refine (sweep_raw A E hs hc hk).trans ?_
  rw [he,A.rise,budget]
  have hp : 0 < 288*M*η*s*log 2 := by
    have hs' := hs.1
    have ha := A.eta
    positivity
  linarith only [mul_le_mul_of_nonneg_left h₀ hp.le]

end
end Rise
