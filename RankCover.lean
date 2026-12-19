import PartialBill
import ClassicalPrices

/-!
Rank realizations on all three taps. The matroid has the entire ground set,
including loops off the support. The weights are nonnegative real numbers.
-/
namespace Rise
noncomputable section
open Module Matroid

def PolyBill (G : Bill) : Prop :=
  G ∅ = 0 ∧ Monotone G ∧ Submodular G

def linDim {k V : Type} [DivisionRing k] [AddCommGroup V] [Module k V]
    (U : Submodule k V) : ℝ := finrank k U

def LinearRank (G : Bill) : Prop :=
  ∃ (k V : Type) (_ : DivisionRing k) (_ : AddCommGroup V) (_ : Module k V)
    (_ : FiniteDimensional k V) (U : Tap → Submodule k V),
    G = fun S : Finset Tap => linDim (S.sup U)

def MatroidRank (G : Bill) : Prop :=
  ∃ M : Matroid Tap, M.E = Set.univ ∧ G = fun S : Finset Tap => ((M.eRk (S : Set Tap)).toNat : ℝ)

theorem linear_poly {G : Bill} (h : LinearRank G) : PolyBill G := by
  obtain ⟨k,V,_,_,_,_,U,rfl⟩ := h
  refine ⟨by simp [linDim], ?_, ?_⟩
  · intro S T hst
    dsimp only [linDim]
    exact_mod_cast Submodule.finrank_mono (Finset.sup_mono (f := U) hst)
  · intro S T
    have inc : (S ∩ T).sup U ≤ S.sup U ⊓ T.sup U :=
      le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
    have hr := Submodule.finrank_mono inc
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (S.sup U) (T.sup U)
    simp only [Finset.sup_union]
    unfold linDim
    exact_mod_cast (show finrank k ↥((S ∩ T).sup U) + finrank k ↥(S.sup U ⊔ T.sup U) ≤
      finrank k ↥(S.sup U) + finrank k ↥(T.sup U) by omega)

theorem matroid_poly {G : Bill} (h : MatroidRank G) : PolyBill G := by
  obtain ⟨M,_,rfl⟩ := h
  have hf (S : Set Tap) : M.eRk S ≠ ⊤ := eRk_ne_top_iff.mpr (M.isRkFinite_set S)
  refine ⟨by simp, ?_, ?_⟩
  · intro S T hst
    dsimp only
    exact_mod_cast ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr hst)) (hf _)
  · intro S T
    have h := ENat.toNat_le_toNat (M.eRk_submod S T) (by simp [ENat.add_eq_top, hf])
    rw [ENat.toNat_add (hf _) (hf _), ENat.toNat_add (hf _) (hf _)] at h
    simp only [Finset.coe_inter, Finset.coe_union]
    exact_mod_cast h

theorem linear_cover (T : Finset Tap) : LinearRank (covers T 1) := by
  let U : Tap → Submodule ℝ ℝ := fun i => if i ∈ T then ⊤ else ⊥
  refine ⟨ℝ,ℝ,inferInstance,inferInstance,inferInstance,inferInstance,U,?_⟩
  funext S
  unfold covers
  split
  · rename_i h
    obtain ⟨i,hi,hs⟩ := h
    have htop : S.sup U = ⊤ := top_unique (by simpa [U,hi] using Finset.le_sup (f := U) hs)
    rw [htop]
    simp [linDim]
  · rename_i h
    have hbot : S.sup U = ⊥ := by
      apply bot_unique
      apply Finset.sup_le
      intro i hs
      have hi : i ∉ T := fun hi => h ⟨i,hi,hs⟩
      simp [U,hi]
    rw [hbot]
    simp [linDim]

theorem matroid_cover (T : Finset Tap) : MatroidRank (covers T 1) := by
  let f : Tap → Unit := fun _ => ()
  let M := (freeOn (Set.univ : Set Unit)).comap f
  refine ⟨(M ↾ (T : Set Tap)) ↾ Set.univ, restrict_ground_eq, ?_⟩
  funext S
  rw [restrict_eRk_eq _ (Set.subset_univ _), restrict_eRk_eq']
  unfold M
  rw [eRk_comap, eRk_freeOn (Set.subset_univ _)]
  unfold covers
  split
  · rename_i h
    obtain ⟨i,hi,hs⟩ := h
    have he : f '' ((S : Set Tap) ∩ T) = {()} := by
      ext u
      exact iff_of_true ⟨i,⟨hs,hi⟩,Subsingleton.elim _ _⟩ (Subsingleton.elim _ _)
    simp [he]
  · rename_i h
    have he : (S : Set Tap) ∩ T = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun ⟨i,hs,hi⟩ => h ⟨i,hi,hs⟩)
    simp [he]

/-- Finite nonnegative linear combinations, built one summand at a time. -/
inductive Weighted (Atom : Bill → Prop) : Bill → Prop where
  | scale {G : Bill} (h : Atom G) (c : ℝ) (hc : 0 ≤ c) : Weighted Atom (fun S => c * G S)
  | add {F G : Bill} (hF : Weighted Atom F) (hG : Weighted Atom G) : Weighted Atom (F + G)

abbrev RankMix := Weighted (fun G => LinearRank G ∨ MatroidRank G)

variable {Atom : Bill → Prop} {F G : Bill}

theorem weighted_poly (h : ∀ G, Atom G → PolyBill G) (hw : Weighted Atom G) : PolyBill G := by
  induction hw with
  | scale hg c hc =>
    obtain ⟨hz,hm,hs⟩ := h _ hg
    refine ⟨by simp [hz], fun _ _ hst => mul_le_mul_of_nonneg_left (hm hst) hc, ?_⟩
    intro S T
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hs S T) hc
  | add _ _ ih ik =>
    obtain ⟨hz,hm,hs⟩ := ih
    obtain ⟨kz,km,ks⟩ := ik
    refine ⟨by simp [hz,kz], fun _ _ hst => add_le_add (hm hst) (km hst), ?_⟩
    intro S T
    simp only [Pi.add_apply]
    linarith only [hs S T, ks S T]

theorem rank_mix_poly (h : RankMix G) : PolyBill G :=
  weighted_poly (fun _ hg => Or.elim hg linear_poly matroid_poly) h

theorem weighted_cover (h : ∀ T, Atom (covers T 1)) (T : Finset Tap) {c : ℝ} (hc : 0 ≤ c) :
    Weighted Atom (covers T c) := by
  have he : covers T c = fun S => c * covers T 1 S := by
    funext S
    unfold covers
    split <;> simp
  rw [he]
  exact Weighted.scale (h T) c hc

theorem best_weighted (h : ∀ T, Atom (covers T 1)) {a p d Δ : ℝ}
    (hf : feasibleBill a p d Δ) : Weighted Atom (bestBill a p d Δ) := by
  obtain ⟨hΔ,hc,hp⟩ := hf
  obtain ⟨ha,hd⟩ := le_min_iff.mp hc
  exact .add (.add (.add (weighted_cover h _ (by linarith))
    (weighted_cover h _ (by linarith))) (weighted_cover h _ (by linarith)))
      (weighted_cover h _ (by linarith))

theorem best_rank_mix {a p d Δ : ℝ} (hf : feasibleBill a p d Δ) : RankMix (bestBill a p d Δ) :=
  best_weighted (fun T => Or.inl (linear_cover T)) hf

end
end Rise
