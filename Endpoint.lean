import Sweep

/-!
Converse at a chosen endpoint for a chain of independent right leaves.
Strictness concerns an actual charge, not a failure to exhibit supply.
-/
namespace Rise
noncomputable section
open Real

variable {s η ρ κ M p r a : ℝ} {P O : Ledger s} {d : Way} {g t : Beam}

def mixAt (s : ℝ) (d : Way) (p r : ℝ) :=
  portion s d * p + (1-portion s d)*r

def segment (s : ℝ) (d : Way) (p r : ℝ) : Beam :=
  ⟨p,(r-p)/edgeB s d⟩

theorem segment_right (hs : Narrow s) (d : Way) (p r : ℝ) :
    segment s d p r (edgeB s d) = r := by
  have he : 0 < edgeB s d := by linarith [(edge_bounds hs d).1]
  simp only [segment,Beam.eval,div_mul_cancel₀ _ he.ne']
  ring

theorem segment_out (s : ℝ) (d : Way) (p r : ℝ) :
    segment s d p r (edgeC s) = mixAt s d p r := by
  simp only [segment,Beam.eval,mixAt,portion]
  ring

theorem eval_dist (g : Beam) (x y : ℝ) : |g x - g y| = |g.slope| * |x-y| := by
  rw [← abs_mul, show g x-g y = g.slope*(x-y) by unfold Beam.eval; ring]

def heightBudget (g : Beam) (κ floor : ℝ) := |g.base| + |g.slope| + κ + |floor| + 1

theorem clearance_aux {floor : ℝ} (hs : Narrow s) (hp : 0 < ρ) (he : ρ ≤ s^2)
    (hk : 0 < κ) (hm : M = heightBudget g κ floor)
    (hv : (|g.slope|+M+|t.slope|+1)*(2*ρ) ≤ κ)
    (hy : r + κ ≤ g (edgeB s d)) (hz : g (edgeC s) + 8*κ ≤ t 0) :
    Clearance s d r g t ρ κ M floor := by
  have hb := (edge_bounds hs d).1
  have hc := (edge_bounds hs d).2.2.1
  have hc' := (edge_bounds hs d).2.2.2.1
  have hm' : 0 < M := by rw [hm,heightBudget]; positivity
  have hs' := (span_bounds hs).2
  have hr : ρ ≤ 1/256 := he.trans (small_square hs).2
  have ha' := mul_nonneg (abs_nonneg t.slope) hp.le
  have ha'' := mul_pos hm' hp
  refine ⟨?_,?_,?_⟩
  · intro u x hu hx
    have h₁ : g x ≤ |g.base| + |g.slope| := by
      have h := mul_le_mul_of_nonneg_right (le_abs_self g.slope) hx.1
      have h' := mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith [hx.2]) (abs_nonneg g.slope)
      unfold Beam.eval
      linarith [le_abs_self g.base]
    have h₂ : 2*u*x-u^2 ≤ 1 := by
      nlinarith [hx.1,hx.2, sq_nonneg (x-u)]
    have h₃ : 1 ≤ edgeB s d-x := by linarith [hx.2]
    rw [ramp_eval]
    unfold heightBudget at hm
    linarith only [hm,h₁,neg_abs_le floor,mul_le_mul_of_nonneg_left h₂ hk.le,
      mul_le_mul_of_nonneg_left h₃ hm'.le]
  · intro u b y hu h0 hm0 h
    have hr' : |y-edgeB s d| ≤ 2*ρ := by
      apply abs_le.mpr
      cases d <;> simp only [band,edgeY] at h <;> constructor <;> linarith
    have h₁ : g (edgeB s d) - g y ≤ |g.slope| * (2*ρ) := by
      refine (le_abs_self _).trans ?_
      rw [eval_dist,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    have h₂ : b*(edgeB s d-y) ≤ M*(2*ρ) := by
      have hu' : edgeB s d-y ≤ 2*ρ := by linarith [(abs_le.mp hr').1]
      exact (mul_le_mul_of_nonneg_left hu' h0).trans
        (mul_le_mul_of_nonneg_right hm0 (by positivity))
    have h₃ : 0 ≤ 2*u*y-u^2 := by
      have hy' : 0 ≤ 2*y-u := by linarith [hu.2,(abs_le.mp hr').1]
      linarith only [mul_nonneg hu.1 hy']
    rw [ramp_eval]
    linarith only [hy,h₁,h₂,mul_nonneg hk.le h₃,hv,ha',hp]
  · intro u b z hu h0 _ h
    have hr' : |z-edgeC s| ≤ 2*ρ := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    have h₁ : g z - g (edgeC s) ≤ |g.slope| * (2*ρ) := by
      refine (le_abs_self _).trans ?_
      rw [eval_dist]
      exact mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    have h₂ : t 0 - t (edgeC s-z) ≤ |t.slope| * (2*ρ) := by
      refine (le_abs_self _).trans ?_
      rw [eval_dist,show (0:ℝ)-(edgeC s-z) = z-edgeC s by ring]
      exact mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    have h₃ : 2*u*z-u^2 ≤ 4 := by
      have hz' : z ≤ 2 := by linarith [h.2]
      linarith [mul_le_mul_of_nonneg_left hz' hu.1, hu.2, sq_nonneg u]
    have h₄ : 0 ≤ edgeB s d-z := by linarith [h.2]
    rw [ramp_eval]
    linarith only [hz,h₁,h₂,mul_le_mul_of_nonneg_left h₃ hk.le,mul_nonneg h0 h₄,hv,ha'',hp,hk]

theorem clearance_radius (hs : Narrow s) (hη : 0 < η) (hk : 0 < κ) (hm : 0 < M)
    (g t : Beam) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ s^2 ∧ ρ ≤ η/16 ∧
      (|g.slope|+M+|t.slope|+1)*(2*ρ) ≤ κ := by
  let q := |g.slope|+M+|t.slope|+1
  have hq : 0 < q := by unfold q; positivity
  refine ⟨min (s^2) (min (η/16) (κ/(2*q))), ?_, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  · exact lt_min (small_square hs).1 (lt_min (by positivity) (by positivity))
  · have h := (min_le_right (s^2) (min (η/16) (κ/(2*q)))).trans (min_le_right _ _)
    have hv := (le_div_iff₀ (by positivity : 0 < 2*q)).mp h
    unfold q at *
    linarith only [hv]

def probeLine (s : ℝ) (d : Way) (p r a : ℝ) := segment s d (p+a) (r+a)
def gapPart (s : ℝ) (d : Way) (p r : ℝ) (t : Beam) :=
  (t 0 - mixAt s d p r)/4

theorem ready_line (hs : Narrow s) (h : mixAt s d p r < t 0)
    (hg : g = probeLine s d p r (gapPart s d p r t))
    (hk : κ = gapPart s d p r t / 8) :
    0 < κ ∧ p < g 0 ∧ r+κ ≤ g (edgeB s d) ∧ g (edgeC s)+8*κ ≤ t 0 := by
  subst g κ
  have hp : 0 < gapPart s d p r t := by unfold gapPart; linarith
  unfold probeLine
  rw [segment_right hs, segment_out]
  refine ⟨by positivity, ?_, by linarith, ?_⟩
  · rw [eval_zero]; change p < p+_
    linarith
  · unfold gapPart mixAt at *
    linarith

theorem advance (E : Link P O d r) (hs : Narrow s) (hP : StrictAt P p) :
    StrictAt O (mixAt s d p r) := by
  intro t ht
  let g := probeLine s d p r (gapPart s d p r t)
  let κ := gapPart s d p r t / 8
  let M := heightBudget g κ P.baseLevel
  obtain ⟨hk,hg,hy,hz⟩ := ready_line (g := g) (κ := κ) hs ht rfl rfl
  have hm : 0 < M := by unfold M heightBudget; positivity
  have hprice := hP g hg
  have hb : 0 < budget s M := by
    have h₁ := (span_bounds hs).1
    have h₂ := hs.1
    have h₃ : 0 < log 2 := by linarith [log2_range.1]
    unfold budget
    positivity
  let η := min (1/1024) (P.charge [g]/(2*budget s M))
  have he : 0 < η := lt_min (by norm_num) (by positivity)
  have hsmall : η ≤ 1/1024 := min_le_left _ _
  have hbudget : η*budget s M < P.charge [g] := by
    have hu : η ≤ P.charge [g]/(2*budget s M) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*budget s M)).mp hu,hprice]
  obtain ⟨ρ,hρ,hr,hl,hv⟩ := clearance_radius hs he hk hm g t
  have hc := clearance_aux hs hρ hr hk (show M = heightBudget g κ P.baseLevel from rfl) hv hy hz
  obtain ⟨A⟩ := mesh_exists hs he hsmall hρ hr hl hk hm
  have h₀ := sweep_bound A E hs hc hk hm
  by_contra! hn
  have hmul := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (A.n:ℝ)*((A.N:ℝ)+1) by positivity) hn
  linarith only [h₀,hbudget,hmul]

end
end Rise
