import EntropyProduct
import RankCover

/-!
Three exact minimax errors of a partial bridge. The same bill is realized
in the finite entropic region and in each of the two rank cones.
-/
namespace Rise
noncomputable section

variable {a p d Δ : ℝ} {F G : Bill} {C : Bill → Prop}

theorem entropy_poly (h : FiniteEntropy G) : PolyBill G := by
  refine ⟨?_, entropy_mono h, entropy_submodular h⟩
  obtain ⟨Ω,B,_,P,X,_,rfl⟩ := h
  have ht : entropyBill P X ∅ = obsH P (fun _ => ()) := by
    apply entropy_same
    intro v w
    simp [observe_eq]
  rw [ht]
  simp [obsH, atomMass, P.total]

structure CommonModel (G : Bill) : Prop where
  finite : FiniteEntropy G
  linear : Weighted LinearRank G
  matroid : Weighted MatroidRank G
  mixed : RankMix G

theorem best_common (hf : feasibleBill a p d Δ) : CommonModel (bestBill a p d Δ) :=
  ⟨best_entropy hf, best_weighted linear_cover hf, best_weighted matroid_cover hf,
    best_rank_mix hf⟩

/-- The intersection alone suffices for the lower inclusion. -/
structure ClassicalClass (C : Bill → Prop) : Prop where
  poly : ∀ G, C G → PolyBill G
  contains : ∀ G, CommonModel G → C G

theorem classical_sandwich (hp : ∀ G, C G → PolyBill G)
    (hi : (∀ G, FiniteEntropy G → C G) ∨ (∀ G, RankMix G → C G)) : ClassicalClass C :=
  ⟨hp, fun G h => hi.elim (fun hf => hf G h.finite) (fun hm => hm G h.mixed)⟩

theorem finite_class : ClassicalClass FiniteEntropy :=
  ⟨fun _ => entropy_poly, fun _ h => h.finite⟩

theorem linear_class : ClassicalClass (Weighted LinearRank) :=
  ⟨fun _ => weighted_poly (fun _ => linear_poly), fun _ h => h.linear⟩

theorem matroid_class : ClassicalClass (Weighted MatroidRank) :=
  ⟨fun _ => weighted_poly (fun _ => matroid_poly), fun _ h => h.matroid⟩

theorem rank_class : ClassicalClass RankMix :=
  ⟨fun _ => rank_mix_poly, fun _ h => h.mixed⟩

theorem poly_class : ClassicalClass PolyBill :=
  ⟨fun _ h => h, fun _ h => entropy_poly h.finite⟩

/-- This optimization allows every decreasing pair, including ones with negative entries. -/
def PairMinimum (F : Bill) (Δ : ℝ) : Prop :=
  IsLeast (pairError F '' {q | Falls q}) (Δ/2)

/-- No conditions on a,p,d are needed when optimizing just two quotes. -/
theorem pair_minimum (a p d : ℝ) (hΔ : 0 ≤ Δ) : PairMinimum (partialBill a p d Δ) Δ := by
  refine ⟨⟨⟨p-d+Δ/2,p-d+Δ/2⟩, by simp [Falls], ?_⟩, ?_⟩
  · rw [pairError,partial_quote]
    dsimp
    rw [show p-d+Δ/2-(p-d) = Δ/2 by ring,
        show p-d+Δ/2-(p-d+Δ) = -(Δ/2) by ring, abs_neg, abs_of_nonneg (by linarith), max_self]
  · rintro _ ⟨q,hq,rfl⟩
    exact partial_pair_lower a p d Δ hq

structure ExactMinima (C : Bill → Prop) (F : Bill) (Δ : ℝ) : Prop where
  total : IsLeast (totalError F '' {G | C G}) (Δ/4)
  marginal : IsLeast (marginalError F '' {G | C G}) (Δ/2)
  quoted : IsLeast ((fun G => pairError F (quote G)) '' {G | C G}) (Δ/2)
  unrestrictedPair : PairMinimum F Δ

/-- A single witness realizes all three optima, including in the full submodular cone. -/
structure DistanceResult (F : Bill) (Δ : ℝ) : Prop where
  witness : ∃ G, CommonModel G ∧ threeErrors F G Δ
  minima : ∀ C, ClassicalClass C → ExactMinima C F Δ
  submodular : ExactMinima Submodular F Δ

theorem best_errors (hf : feasibleBill a p d Δ) :
    threeErrors (partialBill a p d Δ) (bestBill a p d Δ) Δ :=
  partial_exact_of_upper (entropy_submodular (best_entropy hf)) (best_uniform hf)

theorem minima_of_best (hf : feasibleBill a p d Δ) (hs : ∀ G, C G → Submodular G)
    (hc : C (bestBill a p d Δ)) : ExactMinima C (partialBill a p d Δ) Δ := by
  obtain ⟨ht,hm,hq⟩ := best_errors hf
  refine ⟨⟨⟨_,hc,ht⟩,?_⟩, ⟨⟨_,hc,hm⟩,?_⟩, ⟨⟨_,hc,hq⟩,?_⟩, pair_minimum a p d hf.1⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact (partial_lower a p d Δ (hs G hG)).1
  · rintro _ ⟨G,hG,rfl⟩
    exact (partial_lower a p d Δ (hs G hG)).2.1
  · rintro _ ⟨G,hG,rfl⟩
    exact (partial_lower a p d Δ (hs G hG)).2.2

theorem exact_distance (hf : feasibleBill a p d Δ) :
    DistanceResult (partialBill a p d Δ) Δ := by
  have hb := best_common hf
  exact ⟨⟨_,hb,best_errors hf⟩,
    fun _ h => minima_of_best hf (fun _ hg => (h.poly _ hg).2.2) (h.contains _ hb),
    minima_of_best hf (fun _ hg => hg) (entropy_submodular hb.finite)⟩

/-- Necessity and sufficiency for either norm separately, and for simultaneous
attainment. Only monotonicity is used to deduce the parameter conditions. -/
theorem distance_characterization (hΔ : 0 ≤ Δ) (hc : ClassicalClass C) :
    (feasibleBill a p d Δ ↔ ∃ G, C G ∧ totalError (partialBill a p d Δ) G = Δ/4) ∧
    (feasibleBill a p d Δ ↔ ∃ G, C G ∧ marginalError (partialBill a p d Δ) G = Δ/2) ∧
    (feasibleBill a p d Δ ↔ CommonModel (bestBill a p d Δ) ∧ C (bestBill a p d Δ) ∧
      threeErrors (partialBill a p d Δ) (bestBill a p d Δ) Δ ∧
      ExactMinima C (partialBill a p d Δ) Δ) := by
  refine ⟨⟨fun hf => ⟨_,hc.contains _ (best_common hf),(best_errors hf).1⟩,?_⟩,
    ⟨fun hf => ⟨_,hc.contains _ (best_common hf),(best_errors hf).2.1⟩,?_⟩,
    ⟨fun hf => ⟨best_common hf, hc.contains _ (best_common hf),best_errors hf,
      (exact_distance hf).minima C hc⟩,?_⟩⟩
  · rintro ⟨G,hG,he⟩
    exact necessary_total hΔ (hc.poly G hG).2.1 he.le
  · rintro ⟨G,hG,he⟩
    exact necessary_marginal hΔ (hc.poly G hG).2.1 he.le
  · rintro ⟨_,hG,he,_⟩
    exact necessary_total hΔ (hc.poly _ hG).2.1 he.1.le

theorem distance_iff (hΔ : 0 ≤ Δ) :
    DistanceResult (partialBill a p d Δ) Δ ↔ feasibleBill a p d Δ := by
  refine ⟨fun h => ?_, exact_distance⟩
  obtain ⟨G,hG,he⟩ := h.witness
  exact necessary_total hΔ (entropy_mono hG.finite) he.1.le

theorem common_at_zero (h : DistanceResult F Δ) (hΔ : Δ = 0) : CommonModel F := by
  obtain ⟨G,hG,he⟩ := h.witness
  have e : G = F := by
    funext S
    have hu := total_le.mp he.1.le S
    rw [hΔ,zero_div,abs_nonpos_iff] at hu
    exact sub_eq_zero.mp hu
  exact e ▸ hG

theorem submodular_iff_zero (h : DistanceResult F Δ) :
    Submodular F ↔ Δ = 0 := by
  obtain ⟨G,hG,he⟩ := h.witness
  have hz := (total_le.mp he.1.le) ∅
  constructor
  · intro hs
    have h₁ : Δ/4 ≤ totalError F F := h.submodular.total.2 ⟨F,hs,rfl⟩
    have h₂ : totalError F F ≤ 0 := total_le.mpr (by simp)
    linarith [abs_nonneg (G ∅ - F ∅)]
  · exact fun hΔ => entropy_submodular (common_at_zero h hΔ).finite

theorem finite_entropy_iff_zero (h : DistanceResult F Δ) :
    FiniteEntropy F ↔ Δ = 0 :=
  ⟨fun hf => (submodular_iff_zero h).mp (entropy_submodular hf),
    fun hΔ => (common_at_zero h hΔ).finite⟩

theorem feasible_of_physical (hΔ : 0 ≤ Δ) (h : Δ ≤ d) (ha : d ≤ a) (hp : d ≤ p) :
    feasibleBill a p d Δ :=
  ⟨hΔ,le_min (by linarith) (by linarith),by linarith⟩

theorem tariff_distance (hd : 0 ≤ d) (ha : d ≤ a) (hp : d ≤ p) :
    DistanceResult (tariff a p d) d := by
  rw [← partial_full]
  exact exact_distance (feasible_of_physical hd le_rfl ha hp)

end
end Rise
