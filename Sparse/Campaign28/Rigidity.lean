import Sparse.Campaign28.Threshold
import Sparse.Campaign28.Balance

/-! Extracting the Clebsch graph from the threshold twin theorem. -/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Threshold
open Dark Dark.Cycle SparseHalf.Dual
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (h : Info G) (C : Cycle G)

include h in
lemma w_class {z : V} (hz : C.dark z) (y : I → V) (hy : ∀ i, C.Y z i (y i)) (i : I) :
    ∃ x, C.W y i x := by
  let D := C.substitute y (fun j => (hy j).2) (fun j => j=i)
    (fun j => (show ∀ j i : I, j=i → j+1 ≠ i by decide) j i)
  obtain ⟨x,hd⟩ := wt_pos (many_dark h D)
  have hno : ¬ G.Adj (y i) x := by simpa [D,substitute,Cycle.sees] using hd i
  have hall (j : I) (hj : C.sees x j) : j = i := by
    by_contra hn
    have := hd j
    simp only [D,substitute,Cycle.sees,hn, ↓reduceIte] at this
    exact this hj
  refine ⟨x,?_,hall,hno⟩
  by_contra hn
  have hx : C.dark x := fun j hj => hn (hall j hj ▸ hj)
  exact hno (by rw [G.adj_comm, twins h C hx hz]; exact (hy i).1)

include h in
lemma force {a b c d e v w t : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (va : ¬G.Adj a v) (vb : ¬G.Adj b v) (vc : ¬G.Adj c v)
    (vd : ¬G.Adj d v) (ve : ¬G.Adj e v)
    (wa : ¬G.Adj a w) (wb : ¬G.Adj b w) (wc : ¬G.Adj c w)
    (wd : ¬G.Adj d w) (vt : G.Adj v t) (wt : ¬G.Adj w t) : G.Adj w e := by
  let D : Cycle G := ⟨![a,b,c,d,e],by
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea⟩
  have hv : D.dark v := by
    intro i
    fin_cases i
    · exact va
    · exact vb
    · exact vc
    · exact vd
    · exact ve
  by_contra hn
  have hw : D.dark w := by
    intro i
    fin_cases i
    · exact wa
    · exact wb
    · exact wc
    · exact wd
    · exact mt Adj.symm hn
  exact wt (by rw [twins h D hw hv];exact vt)

include h in
lemma base_hits {z : V} {y : I → V} (hy : ∀ i, C.Y z i (y i)) {w : V} (hw : C.W y 0 w) :
    G.Adj w (y 3) ∧ G.Adj w (y 2) := by
  have wy (i : I) (hi : i ≠ 0) : ¬G.Adj (C.v i) w := fun he => hi (hw.2.1 i he)
  have cy (i j : I) (hij : i ≠ j+1 ∧ i ≠ j+4) : ¬G.Adj (C.v i) (y j) := by
    intro he
    exact hij.2 ((pair_only h C (hy j).2 he).resolve_left hij.1)
  have yy (i j : I) : ¬G.Adj (y i) (y j) := noTri h (hy i).1.symm (hy j).1.symm
  constructor
  · exact force h (a := C.v 4) (b := y 0) (c := C.v 1) (d := C.v 2)
      (e := y 3) (v := y 4) (w := w) (t := C.v 3)
      (hy 0).2.1 (hy 0).2.2.symm (C.edges 1) (hy 3).2.1 (hy 3).2.2.symm
      (cy 4 4 (by decide)) (yy 0 4) (cy 1 4 (by decide)) (cy 2 4 (by decide)) (yy 3 4)
      (wy 4 (by decide)) hw.2.2 (wy 1 (by decide)) (wy 2 (by decide))
      (hy 4).2.1.symm (mt Adj.symm (wy 3 (by decide)))
  · exact force h (a := C.v 1) (b := y 0) (c := C.v 4) (d := C.v 3)
      (e := y 2) (v := y 1) (w := w) (t := C.v 2)
      (hy 0).2.2 (hy 0).2.1.symm (C.edges 3).symm (hy 2).2.2 (hy 2).2.1.symm
      (cy 1 1 (by decide)) (yy 0 1) (cy 4 1 (by decide)) (cy 3 1 (by decide)) (yy 2 1)
      (wy 1 (by decide)) hw.2.2 (wy 4 (by decide)) (wy 3 (by decide))
      (hy 1).2.2.symm (mt Adj.symm (wy 2 (by decide)))

def rotate (i : I) : Cycle G := ⟨fun j => C.v (i+j), fun j => by
  rw [← add_assoc]
  exact C.edges _⟩

omit [Fintype V] in
lemma rotate_y {z : V} {y : I → V} (hy : ∀ i, C.Y z i (y i)) (i j : I) :
    (rotate C i).Y z j (y (i+j)) := by
  simpa only [rotate,Y,pair,Cycle.sees,← add_assoc] using hy (i+j)

omit [Fintype V] in
lemma rotate_w {y w : I → V} (hw : ∀ i, C.W y i (w i)) (i j : I) :
    (rotate C i).W (fun k => y (i+k)) j (w (i+j)) := by
  exact ⟨(hw _).1,fun k he => add_left_cancel ((hw _).2.1 (i+k) he),(hw _).2.2⟩

include h in
lemma w_hits {z : V} {y w : I → V} (hy : ∀ i, C.Y z i (y i))
    (hw : ∀ i, C.W y i (w i)) (i : I) {j : I} (hj : j = i+2 ∨ j = i+3) :
    G.Adj (w i) (y j) := by
  have hh := base_hits h (rotate C i) (y := fun j => y (i+j))
    (rotate_y C hy i) (rotate_w C hw i 0)
  rw [add_zero] at hh
  rcases hj with rfl|rfl
  · exact hh.2
  · exact hh.1


include h in
lemma base_edge {z : V} (hz : C.dark z) {y w : I → V} (hy : ∀ i, C.Y z i (y i))
    (hw : ∀ i, C.W y i (w i)) : G.Adj (w 2) (w 0) := by
  have cy (i j : I) (hij : i ≠ j+1 ∧ i ≠ j+4) : ¬G.Adj (C.v i) (y j) := by
    intro he
    exact hij.2 ((pair_only h C (hy j).2 he).resolve_left hij.1)
  have cw (i j : I) (he : i ≠ j) : ¬ G.Adj (C.v i) (w j) :=
    fun ha => he ((hw _).2.1 i ha)
  exact force h (a := C.v 0) (b := y 1) (c := z) (d := y 3) (e := w 0)
    (v := C.v 3) (w := w 2) (t := C.v 4)
    (hy 1).2.1 (hy 1).1.symm (hy 3).1 (w_hits h C hy hw 0 (j := 3) (by decide)).symm
    (hw 0).1.symm (noTri h (C.edges 4).symm (C.edges 3)) (mt Adj.symm (cy 3 1 (by decide)))
    (mt Adj.symm (hz 3)) (mt Adj.symm (cy 3 3 (by decide))) (mt Adj.symm (cw 3 0 (by decide)))
    (cw 0 2 (by decide)) (noTri h (hy 1).2.2.symm (hw 2).1.symm)
    (noTri h (hy 4).1 (w_hits h C hy hw 2 (j := 4) (by decide)))
    (noTri h (hy 3).2.1.symm (hw 2).1.symm)
    (C.edges 3) (mt Adj.symm (cw 4 2 (by decide)))

include h in
lemma w_edge {z : V} (hz : C.dark z) {y w : I → V} (hy : ∀ i, C.Y z i (y i))
    (hw : ∀ i, C.W y i (w i)) (i : I) : G.Adj (w i) (w (i+2)) := by
  have hh := base_edge h (rotate C i) (z := z) (y := fun j => y (i+j)) (w := fun j => w (i+j))
    (fun j => hz _) (rotate_y C hy i) (rotate_w C hw i)
  simpa only [add_zero] using hh.symm

include h C in
set_option maxHeartbeats 2000000 in
theorem extract : Nonempty (Copy G) := by
  obtain ⟨z,hz⟩ := wt_pos (many_dark h C)
  choose y hy using (fun j => wt_pos (y_pos h C z hz j))
  choose w hw using w_class h C hz y hy
  let f : Site → V := ![z, y 0, y 1, w 3, y 2, C.v 1, w 4, w 1, y 3, C.v 4, C.v 2, C.v 3, w 0, C.v 0, w 2, y 4]
  have he (i j : Site) (hij : j ∈ forward i) : G.Adj (f i) (f j) := by
    fin_cases i <;> simp [forward] at hij
    · rcases hij with rfl|rfl|rfl|rfl|rfl
      · exact (hy 0).1
      · exact (hy 1).1
      · exact (hy 2).1
      · exact (hy 3).1
      · exact (hy 4).1
    · rcases hij with rfl|rfl
      · exact (hy 0).2.1.symm
      · exact (hy 0).2.2.symm
    · rcases hij with rfl|rfl
      · exact (hy 1).2.1.symm
      · exact (hy 1).2.2.symm
    · rcases hij with rfl|rfl|rfl
      · exact w_hits h C hy hw 3 (j := 0) (by decide)
      · exact w_hits h C hy hw 3 (j := 1) (by decide)
      · exact w_edge h C hz hy hw 3
    · rcases hij with rfl|rfl
      · exact (hy 2).2.1.symm
      · exact (hy 2).2.2.symm
    · rcases hij with rfl|rfl
      · exact C.edges 1
      · exact (hw 1).1
    · rcases hij with rfl|rfl|rfl
      · exact w_hits h C hy hw 4 (j := 1) (by decide)
      · exact w_hits h C hy hw 4 (j := 2) (by decide)
      · exact w_edge h C hz hy hw 4
    · rcases hij with rfl|rfl|rfl
      · exact w_hits h C hy hw 1 (j := 3) (by decide)
      · exact w_hits h C hy hw 1 (j := 4) (by decide)
      · exact w_edge h C hz hy hw 1
    · rcases hij with rfl|rfl
      · exact (hy 3).2.1.symm
      · exact (hy 3).2.2.symm
    · rcases hij with rfl|rfl
      · exact C.edges 4
      · exact (hw 4).1
    · rcases hij with rfl|rfl
      · exact C.edges 2
      · exact (hw 2).1
    · rcases hij with rfl|rfl
      · exact C.edges 3
      · exact (hw 3).1
    · rcases hij with rfl|rfl|rfl
      · exact w_hits h C hy hw 0 (j := 2) (by decide)
      · exact w_hits h C hy hw 0 (j := 3) (by decide)
      · exact w_edge h C hz hy hw 0
    · rcases hij with rfl|rfl
      · exact C.edges 0
      · exact (hw 0).1
    · rcases hij with rfl|rfl|rfl
      · exact w_hits h C hy hw 2 (j := 4) (by decide)
      · exact w_hits h C hy hw 2 (j := 0) (by decide)
      · exact w_edge h C hz hy hw 2
    · rcases hij with rfl|rfl
      · exact (hy 4).2.1.symm
      · exact (hy 4).2.2.symm
  refine ⟨f, fun i j hij => ?_⟩
  exact (orientation i j hij).elim (he i j) (fun h => (he j i h).symm)




include h in
theorem complete (Q : Copy G) (x : V) : ∃ i, G.Adj x = G.Adj (Q.f i) := by
  obtain ⟨k,hk⟩ := cover (fun i => G.Adj (Q.f i) x) (fun i j he hi hj =>
    noTri h hi hj (Q.edges i j he))
  let D : Cycle G := ⟨fun i => Q.f (rings k i), fun i => Q.edges _ _ (ring_adj k i)⟩
  refine ⟨root k, twins h D hk ?_⟩
  intro i hi
  obtain ⟨u,hu,hv⟩ := two_step (rings k i) (root k) (root_dark k i)
  exact noTri h (Q.edges _ _ hu) (Q.edges _ _ hv) hi

include h C in
theorem clebsch (cap : Capped G) :
    ∃ c : V → Site, (∀ x y, G.Adj x y ↔ link (c x) (c y) = true) ∧
      ∀ i, 16 * {x | c x = i}.ncard = Fintype.card V := by
  obtain ⟨Q⟩ := extract h C
  choose c hc using complete h Q
  refine ⟨c,fun x y => ?_,Q.balanced h.tf cap c hc⟩
  rw [hc x, G.adj_comm, hc y, G.adj_comm, Q.exact_link h.tf]

/-- At every finite order, Case B strictly above Petersen minimum degree
admits a half with the stronger Clebsch bound. -/
theorem caseB (tf : G.CliqueFree 3)
    (hu : ∀ x y, x ≠ y → ¬G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V)
    (hd : ∀ x, 3 * Fintype.card V < 10 * (G.neighborSet x).ncard) :
    ∃ s : Set V, 2 * s.ncard ≥ Fintype.card V ∧
      64 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases hh : ∃ x, 2 * (G.neighborSet x).ncard ≥ Fintype.card V
  · obtain ⟨x,hx⟩ := hh
    exact sharp_of_indep _ (G.isIndepSet_neighborSet_of_triangleFree tf x) hx
  push Not at hh
  have hu' : ∀ x y, ¬ G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V := by
    intro x y hn
    by_cases he : x = y
    · subst y; rw [Set.union_self]; exact (hh x).le
    exact hu _ _ he hn
  have hi : Info G := by
    refine Info.of_bound tf hd (fun x y hn => ?_)
    have hu₀ := hu' y x (mt Adj.symm hn)
    have hd₀ := hd y
    have he := diff_eq (G.Adj y) (G.Adj x)
    simp only [wt_card] at he
    change 26 * (G.neighborSet y ∪ G.neighborSet x).ncard = 26 * (G.neighborSet y).ncard +
      26 * (G.neighborSet x \ G.neighborSet y).ncard at he
    omega
  have cap : Capped G := by
    intro x y _ hn
    rw [wt_card]
    change 26 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ 13 * Fintype.card V
    have := hu' x y hn
    omega
  by_cases hc : Nonempty (Cycle G)
  · obtain ⟨Q⟩ := extract hi hc.some
    exact Q.half_of_cover tf cap (complete hi Q)
  · exact bipartite tf (fun x y hn => by have := (common hi x y hn).1; omega) hc

end SparseHalf.Threshold
