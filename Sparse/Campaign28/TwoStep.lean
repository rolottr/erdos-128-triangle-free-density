import Sparse.Campaign28.Independent

/-!
Two test halves following the mixture in Independent.lean.
The n²/64 conclusion also occurs in damred, OMA PR 405223, which
includes a stronger result for sparse second neighborhoods.
When the second neighborhood is independent, its complement outside
the first neighborhood has no edges back to the first neighborhood.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.TwoStep
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Bound (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧ 2 * ((G.induce s).edgeSet.ncard : ℝ) ≤ b

lemma weighted {x : V → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hm : (Fintype.card V : ℝ) ≤ 2 * mass x) {b : ℝ} (hf : form G x x ≤ b) : Bound G b := by
  have hc : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ mass x := by
    refine le_trans (Nat.cast_div_le (n := 2)) ?_
    push_cast
    linarith
  obtain ⟨s, hs, he⟩ := round_down G x hx _ hc
  exact ⟨s, by omega, he.trans hf⟩

lemma degree_one (i : V) : deg G (fun _ => 1) i = mass (mark (G.neighborSet i)) := by
  unfold deg mass
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [adj, mark, SimpleGraph.mem_neighborSet, h]

lemma fill_all (s t : Set V) (p : ℝ) :
    form G (fill s t p) (fill s t p) = form G (mark s) (mark s) +
      2 * p * form G (mark s) (mark t) + p^2 * form G (mark t) (mark t) := by
  have H (y : V → ℝ) : form G (fill s t p) y = form G (mark s) y + p * form G (mark t) y := by
    simp only [form, fill, sum_add_distrib, add_mul, mul_assoc, mul_sum]
  rw [H, form_swap G (mark s), H, form_swap G (mark t) (fill s t p), H,
    form_swap G (mark t) (mark s)]
  ring

lemma average {p a m A B E F D : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : E+F+D ≤ a*m) :
    min (A + 2*p*E+p^2*D) (B + 2*(1-p)*F+(1-p)^2*D) ≤
      (1-p^2)*A + p^2*B + 2*p*(1-p)*(E + a*(p*m)) := by
  let L := A + 2*p*E+p^2*D
  let R := B + 2*(1-p)*F+(1-p)^2*D
  have hl : 0 ≤ 1 - p^2 := by nlinarith [hp.1,hp.2]
  have hr : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  calc
    min L R = (1-p^2)*min L R + p^2*min L R := by ring
    _ ≤ (1-p^2)*L + p^2*R := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hl)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
    _ = (1-p^2)*A + p^2*B + 2*p*(1-p)*(E + p*(E+F+D)) := by unfold L R; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*p^2*(1-p) by positivity)
      linarith

lemma pair (A B C : Set V)
    (hpart : ∀ i, mark A i + mark B i + mark C i = 1)
    (ha : ∀ i ∈ C, i ∉ A) (hb : ∀ i ∈ C, i ∉ B)
    (d p : ℝ) (hd : ∀ i ∈ C, deg G (fun _ => 1) i ≤ d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hm : 2 * (mass (mark A) + p * mass (mark C)) = Fintype.card V) :
    Bound G ((1-p^2)*form G (mark A) (mark A) + p^2*form G (mark B) (mark B) +
      2*p*(1-p)*(form G (mark A) (mark C) + d*(p*mass (mark C)))) := by
  have hmass : mass (mark A) + mass (mark B) + mass (mark C) = (Fintype.card V : ℝ) := by
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp [hpart]
  have he : form G (mark A) (mark C) + form G (mark B) (mark C) + form G (mark C) (mark C) ≤
      d * mass (mark C) := by
    have hh := form_bound G C (fun _ => 1) d hd
    rw [form_swap, mul_comm] at hh
    unfold form at hh ⊢
    simpa only [← sum_add_distrib, ← add_mul, hpart] using hh
  have hav := average hp he (A := form G (mark A) (mark A)) (B := form G (mark B) (mark B))
  rcases min_le_iff.mp hav with hl|hr
  · apply weighted G (fill_cap A C ha p hp)
    · rw [fill_mass]
      exact hm.ge
    · rwa [fill_all]
  · apply weighted G (fill_cap B C hb (1-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩)
    · rw [fill_mass]
      linarith
    · rwa [fill_all]

def second (x : V) : Set V := {z | ∃ y, G.Adj x y ∧ G.Adj y z}

omit [Fintype V] in
lemma disjoint (h : G.CliqueFree 3) (x : V) (z : V) (hz : z ∈ second G x) :
    z ∉ G.neighborSet x := by
  obtain ⟨y,hxy,hyz⟩ := hz
  exact htf hxy hyz
where
  htf {y : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False :=
    G.isIndepSet_neighborSet_of_triangleFree h x hxy hxz hyz.ne hyz

lemma safe {s : Set V} (hs : G.IsIndepSet s)
    (hh : (Fintype.card V : ℝ) ≤ 2 * mass (mark s)) :
    Bound G ((Fintype.card V : ℝ)^2/32) := by
  apply weighted G (mark_range s) hh
  rw [zero_form G s hs]
  positivity

theorem at_maximum (h : G.CliqueFree 3) (x : V)
    (hmax : ∀ i, (G.neighborSet i).ncard ≤ (G.neighborSet x).ncard)
    (hi : G.IsIndepSet (second G x)) :
    Bound G ((Fintype.card V : ℝ)^2/32) := by
  let A := G.neighborSet x
  let B := second G x
  let C := (A ∪ B)ᶜ
  let a := mass (mark A)
  let n : ℝ := Fintype.card V
  have ha : G.IsIndepSet A := G.isIndepSet_neighborSet_of_triangleFree h x
  by_cases h₁ : n ≤ 2*a
  · exact safe G ha h₁
  by_cases h₂ : n ≤ 2*mass (mark B)
  · exact safe G hi h₂
  have hpart : ∀ i, mark A i + mark B i + mark C i = 1 := by
    intro i
    by_cases hbi : i ∈ B
    · have hai : i ∉ A := disjoint G h x i hbi
      simp [C, mark,hai,hbi]
    · by_cases hai : i ∈ A <;> simp [C,mark,hai,hbi]
  have htotal : a + mass (mark B) + mass (mark C) = n := by
    unfold a mass n
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp [hpart]
  have haC : ∀ i ∈ C, i ∉ A := fun _ h h' => h (Or.inl h')
  have hbC : ∀ i ∈ C, i ∉ B := fun _ h h' => h (Or.inr h')
  have hd : ∀ i ∈ C, deg G (fun _ => 1) i ≤ a := by
    intro i _
    unfold a A
    rw [degree_one,mass_mark,mass_mark]
    exact_mod_cast hmax i
  have he : form G (mark A) (mark C) = 0 := by
    rw [form_eq]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hia : i ∈ A
    · by_cases hij : G.Adj i j
      · have hj : j ∉ C := fun hj => hbC j hj ⟨i,hia,hij⟩
        simp [mark,hj]
      · simp [adj,hij]
    · simp [mark,hia]
  have hc : 0 < mass (mark C) := by linarith
  let p := (n/2-a) / mass (mark C)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hc.le, (div_le_iff₀ hc).mpr (by linarith)⟩
  have hr : p * mass (mark C) = n/2-a := div_mul_cancel₀ _ (ne_of_gt hc)
  have hm : 2 * (a + p * mass (mark C)) = n := by linarith
  have res := pair G A B C hpart haC hbC a p hd hp hm
  rw [zero_form G A ha, zero_form G B hi, he, hr] at res
  obtain ⟨s,hs,hs'⟩ := res
  refine ⟨s,hs,hs'.trans ?_⟩
  have h₀ : 0 ≤ a := by unfold a; rw [mass_mark]; positivity
  have hh : 0 ≤ a * (n/2-a) := mul_nonneg h₀ (by linarith)
  have hp' : 2*p*(1-p) ≤ 1/2 := by nlinarith [sq_nonneg (2*p-1)]
  change _ ≤ n^2/32
  linarith [mul_le_mul_of_nonneg_right hp' hh, sq_nonneg (n - 4*a)]

theorem no_pentagon (h : G.CliqueFree 3)
    (hc : ∀ x u v w z, G.Adj x u → G.Adj u v → G.Adj v w → G.Adj w z → ¬G.Adj z x) :
    ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧
      64 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  cases isEmpty_or_nonempty V with
  | inl he =>
    refine ⟨∅,by simp,?_⟩
    have hz := mark_form G (∅ : Set V)
    simp [form,mark] at hz
    simp [hz]
  | inr ne =>
    obtain ⟨x,_,hmax⟩ := exists_max_image univ (fun i => (G.neighborSet i).ncard) univ_nonempty
    have hi : G.IsIndepSet (second G x) := by
      intro v hv w hw _ hvw
      obtain ⟨u,hxu,huv⟩ := hv
      obtain ⟨z,hxz,hzw⟩ := hw
      exact hc _ _ _ _ _ hxu huv hvw hzw.symm hxz.symm
    obtain ⟨s,hs,he⟩ := at_maximum G h x (fun i => hmax i (mem_univ i)) hi
    refine ⟨s,hs,?_⟩
    have hh : 64 * ((G.induce s).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by linarith
    exact_mod_cast hh

end SparseHalf.TwoStep
