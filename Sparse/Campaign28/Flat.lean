import Sparse.Campaign28.Core
import Sparse.Campaign28.Dark

/-!
The endpoint where every distinguishable nonedge has directed
neighborhood difference exactly n/5. No regularity is assumed.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Flat
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev d (x : V) := (G.neighborSet x).ncard
abbrev gap (x y : V) := (G.neighborSet x \ G.neighborSet y).ncard
def twins (x : V) := {y | G.Adj y = G.Adj x}

def Exact : Prop := ∀ x y, ¬ G.Adj x y → G.Adj x ≠ G.Adj y →
    5 * gap G x y = Fintype.card V

variable (tf : G.CliqueFree 3) (eq : Exact G)

lemma split_neighbors (x y : V) :
    gap G x y + (G.neighborSet x ∩ G.neighborSet y).ncard = d G x := by
  rw [gap,← Set.ncard_union_eq (by
    exact Set.disjoint_left.mpr fun _ h h' => h.2 h'.2)]
  congr 1
  ext
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

include eq in
lemma equal_d {x y : V} (hn : ¬ G.Adj x y) (hne : G.Adj x ≠ G.Adj y) : d G x = d G y := by
  have := eq x y hn hne
  have := eq y x (mt Adj.symm hn) (Ne.symm hne)
  have := split_neighbors G x y
  have hy := split_neighbors G y x
  rw [Set.inter_comm] at hy
  omega

omit [Fintype V] in
lemma miss {x y : V} (he : G.Adj x y) : G.Adj x ≠ G.Adj y := by
  intro hh
  rw [hh] at he
  exact he.ne rfl

include tf eq in
lemma gap_sum (x : V) :
    5 * (∑ y, gap G x y) + Fintype.card V * (twins G x).ncard + Fintype.card V * d G x =
    5 * d G x * d G x + Fintype.card V * Fintype.card V := by
  let n := Fintype.card V
  have H (y : V) :
      5 * gap G x y + n * (if y ∈ twins G x then 1 else 0) +
        n * (if G.Adj x y then 1 else 0) =
      5 * d G x * (if G.Adj x y then 1 else 0) + n := by
    by_cases he : G.Adj x y
    · have hne : y ∉ twins G x := Ne.symm (miss G he)
      have hd : G.neighborSet x \ G.neighborSet y = G.neighborSet x := by
        ext z
        refine ⟨fun hz => hz.1,fun hz => ⟨hz,?_⟩⟩
        intro hy
        exact G.isIndepSet_neighborSet_of_triangleFree tf x he hz
          (show G.Adj y z from hy).ne hy
      simp [gap,hd,d,he,hne]
    by_cases ht : y ∈ twins G x
    · have hh : G.neighborSet y = G.neighborSet x := by
        ext z
        simp only [SimpleGraph.mem_neighborSet,show G.Adj y = G.Adj x from ht]
      simp [gap,he,ht,hh]
    have hne : G.Adj x ≠ G.Adj y := fun h => ht h.symm
    simpa [he,ht] using eq x y he hne
  have hs := sum_congr (s₁ := univ) rfl (fun y _ => H y)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hs
  rw [Penta.sum_ind,Penta.sum_ind] at hs
  exact hs

lemma common_sum (x : V) (hl : ∀ i, d G x ≤ d G i) :
    d G x * d G x ≤ ∑ y, (G.neighborSet x ∩ G.neighborSet y).ncard := by
  let p (i : V) := if G.Adj x i then 1 else 0
  have hp : ∑ i, p i = d G x := Penta.sum_ind (G.Adj x)
  have hh (y : V) : (G.neighborSet x ∩ G.neighborSet y).ncard =
      ∑ i, if G.Adj x i ∧ G.Adj y i then 1 else 0 := (Penta.sum_ind (fun i => G.Adj x i ∧ G.Adj y i)).symm
  simp_rw [hh]
  rw [sum_comm]
  calc
    d G x * d G x = ∑ i, p i * d G x := by rw [← sum_mul,hp]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases he : G.Adj x i
      · simp only [p,he,ite_true,one_mul,true_and]
        rw [Penta.sum_ind]
        have heq : {y | G.Adj y i} = G.neighborSet i := by
          ext y
          exact G.adj_comm y i
        rw [heq]
        exact hl i
      · simp [p,he]

include tf eq in
lemma many (x : V) (hl : ∀ i, d G x ≤ d G i)
    (hx : 10 * d G x ≠ 3 * Fintype.card V) :
    Fintype.card V < 10 * (twins G x).ncard := by
  have H := gap_sum G tf eq x
  have h₀ := common_sum G x hl
  have hh := sum_congr (s₁ := univ) rfl (fun y _ => split_neighbors G x y)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  by_contra! h
  have hn : (10 : ℤ) * d G x - 3 * Fintype.card V ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hx)
  have hp := sq_pos_of_ne_zero hn
  have hc := Nat.mul_le_mul_right (Fintype.card V) h
  zify at H h₀ hh hc
  linarith

omit [Fintype V] in
lemma apart {x y : V} (hne : G.Adj x ≠ G.Adj y) : Disjoint (twins G x) (twins G y) :=
  Set.disjoint_left.mpr fun _ (ha : G.Adj _ = G.Adj x) (hb : G.Adj _ = G.Adj y) =>
    hne (ha.symm.trans hb)

omit [Fintype V] in
lemma as_set {x t : V} (ht : t ∈ twins G x) (u : V) :
    G.Adj u t ↔ G.Adj u x := by rw [G.adj_comm,show G.Adj t = G.Adj x from ht,G.adj_comm]

omit [Fintype V] in
lemma included {x u y : V} (hx : x ∈ G.neighborSet u \ G.neighborSet y) :
    twins G x ⊆ G.neighborSet u \ G.neighborSet y := by
  intro t ht
  exact ⟨(as_set G ht u).mpr hx.1,mt (as_set G ht y).mp hx.2⟩

include tf eq in
lemma large_twins {x y : V} (hl : ∀ i, d G x ≤ d G i)
    (hx : 10 * d G x ≠ 3 * Fintype.card V)
    (hn : ¬ G.Adj x y) (hne : G.Adj x ≠ G.Adj y) :
    Fintype.card V ≤ 5 * (twins G x).ncard := by
  have hp := Fintype.card_pos_iff.mpr (Nonempty.intro x)
  obtain ⟨u,hu,huy⟩ := Set.nonempty_of_ncard_ne_zero
    (show (G.neighborSet x \ G.neighborSet y).ncard ≠ 0 from by
      have := eq x y hn hne
      unfold gap at this
      omega)
  change G.Adj x u at hu
  change ¬G.Adj y u at huy
  have hu' : G.Adj u ≠ G.Adj y := fun he => hn (by rw [G.adj_comm,← he]; exact hu.symm)
  have hc := eq u y (mt Adj.symm huy) hu'
  unfold gap at hc
  suffices hh : G.neighborSet u \ G.neighborSet y ⊆ twins G x from by
    have := Set.ncard_le_ncard hh
    omega
  intro v hv
  by_contra ht
  have hvy : G.Adj v ≠ G.Adj y := fun he => huy (by rw [← he]; exact (show G.Adj u v from hv.1).symm)
  have hd : d G x = d G v :=
    (equal_d G eq hn hne).trans (equal_d G eq (mt Adj.symm hv.2) hvy).symm
  have hh : twins G x ∪ twins G v ⊆ G.neighborSet u \ G.neighborSet y :=
    Set.union_subset (included G ⟨hu.symm,mt Adj.symm hn⟩) (included G hv)
  have : G.Adj x ≠ G.Adj v := fun he => ht he.symm
  have hs := Set.ncard_le_ncard hh
  rw [Set.ncard_union_eq (apart G this)] at hs
  have h₁ := many G tf eq x hl hx
  have h₂ := many G tf eq v (by rw [← hd]; exact hl) (by rwa [← hd])
  omega

include tf eq in
lemma exact_half {x y : V} (hd : 10 * d G x = 3 * Fintype.card V)
    (hn : ¬ G.Adj x y) (hne : G.Adj x ≠ G.Adj y) : Good G := by
  let A := G.neighborSet x
  let B := G.neighborSet y \ G.neighborSet x
  have hA := G.isIndepSet_neighborSet_of_triangleFree tf x
  have hB : G.IsIndepSet B := fun _ h _ k =>
    G.isIndepSet_neighborSet_of_triangleFree tf y h.1 k.1
  have hb : 5 * B.ncard = Fintype.card V := eq y x (mt Adj.symm hn) (Ne.symm hne)
  have ha : 10 * A.ncard = 3 * Fintype.card V := hd
  have he : form G (mark B) (mark A) ≤ mass (mark B) * ((Fintype.card V : ℝ) / 10) := by
    apply form_bound
    intro v hv
    have hnv : G.Adj x ≠ G.Adj v := by
      intro he
      exact hn (by rw [he]; exact (show G.Adj y v from hv.1).symm)
    have hq := eq x v hv.2 hnv
    have := split_neighbors G x v
    rw [mark_deg,mass_mark,Set.inter_comm,le_div_iff₀ (by norm_num),mul_comm]
    unfold A
    exact_mod_cast (show 10 * (G.neighborSet x ∩ G.neighborSet v).ncard ≤ Fintype.card V by omega)
  apply good_of_weight G (fill A B 1) (fill_cap A B (fun _ hv => hv.2) 1 ⟨by norm_num,le_rfl⟩)
  · rw [fill_mass,mass_mark,mass_mark,one_mul]
    exact_mod_cast (show 2 * (A.ncard + B.ncard) = Fintype.card V by omega)
  rw [fill_form G _ _ _ hA,zero_form G B hB,form_swap]
  have hb' : 5 * mass (mark B) = (Fintype.card V : ℝ) := by rw [mass_mark]; exact_mod_cast hb
  linarith [congrArg (fun z : ℝ => z * (Fintype.card V : ℝ)) hb']

include tf eq in
theorem flat : Good G := by
  by_contra bad
  have sm (s : Set V) (hs : G.IsIndepSet s) : 5 * s.ncard < 2 * Fintype.card V :=
    lt_of_not_ge fun h => bad (large_independent G tf s hs h)
  have hp : Nonempty V := Fintype.card_pos_iff.mp (by
    have := sm ∅ (by intro a ha; contradiction)
    omega)
  obtain ⟨x,_,hl⟩ := exists_min_image univ (d G) univ_nonempty
  have hh : ∃ y, ¬ G.Adj x y ∧ G.Adj x ≠ G.Adj y := by
    by_contra! h
    have hae : G.IsIndepSet (G.neighborSet x)ᶜ := by
      intro u hu v hv _ he
      rw [← h u hu] at he
      exact hv he
    have := sm _ hae
    have := sm _ (G.isIndepSet_neighborSet_of_triangleFree tf x)
    have hc := Set.ncard_add_ncard_compl (G.neighborSet x)
    rw [Nat.card_eq_fintype_card] at hc
    omega
  obtain ⟨y,hn,hne⟩ := hh
  have hd := equal_d G eq hn hne
  by_cases hx : 10 * d G x = 3 * Fintype.card V
  · exact bad (exact_half G tf eq hx hn hne)
  have ht₁ := large_twins G tf eq (fun i => hl i (mem_univ i)) hx hn hne
  have ht₂ := large_twins G tf eq (x := y) (fun i => by rw [← hd]; exact hl i (mem_univ i))
    (by rwa [← hd]) (mt Adj.symm hn) (Ne.symm hne)
  have hi : G.IsIndepSet (twins G x ∪ twins G y) := by
    intro u hu v hv _ he
    rcases hu with hu|hu <;> rcases hv with hv|hv <;>
      have hv' := (as_set G hv u).mp he <;>
      rw [show G.Adj u = _ from hu] at hv'
    · exact hv'.ne rfl
    · exact hn hv'
    · exact hn hv'.symm
    · exact hv'.ne rfl
  have ht := sm _ hi
  rw [Set.ncard_union_eq (apart G hne)] at ht
  omega


open Dark

set_option maxHeartbeats 1500000 in
lemma cycle_count : ∀ s : I → Bool, (∀ i, (s i && s (i+1)) = false) →
    (∃ i, s i = true) → (∑ i, (s i && !(s (i+2))).toNat) = 1 := by decide

include tf in
lemma on_cycle (C : Cycle G) (dom : ∀ x, ∃ i, G.Adj (C.v i) x)
    (hu : ∀ x y, ¬ G.Adj x y → 5 * gap G x y ≤ Fintype.card V) :
    5 * gap G (C.v 0) (C.v 2) = Fintype.card V := by
  let f (i : I) := gap G (C.v i) (C.v (i+2))
  have hl (i : I) : 5 * f i ≤ Fintype.card V := by
    refine hu _ _ fun he => ?_
    have ht : G.Adj (C.v (i+1)) (C.v (i+2)) := by
      rw [show i+2=i+1+1 from (show ∀ j : I, j+2=j+1+1 by decide) i]
      exact C.edges _
    exact G.isIndepSet_neighborSet_of_triangleFree tf _ (C.edges i) he ht.ne ht
  have he (i : I) : f i = ∑ x, (C.pattern x i && !(C.pattern x (i+2))).toNat := by
    have hh := Penta.sum_ind (fun x => G.Adj (C.v i) x ∧ ¬ G.Adj (C.v (i+2)) x)
    refine hh.symm.trans (sum_congr rfl fun x _ => ?_)
    by_cases h : G.Adj (C.v i) x <;> by_cases k : G.Adj (C.v (i+2)) x <;>
      simp [Cycle.pattern,Cycle.sees,h,k]
  have hs : ∑ i, f i = Fintype.card V := by
    simp_rw [he]
    rw [sum_comm]
    have hc (x : V) : (∑ i, (C.pattern x i && !(C.pattern x (i+2))).toNat) = 1 := by
      apply cycle_count
      · intro i
        have hn : G.Adj (C.v i) x → ¬ G.Adj (C.v (i+1)) x := fun a b =>
          G.isIndepSet_neighborSet_of_triangleFree tf x a.symm b.symm (C.edges i).ne (C.edges i)
        by_cases hi : G.Adj (C.v i) x
        · simp [Cycle.pattern,Cycle.sees,hi,hn hi]
        · simp [Cycle.pattern,Cycle.sees,hi]
      · obtain ⟨i,hi⟩ := dom x
        exact ⟨i,by simp [Cycle.pattern,Cycle.sees,hi]⟩
    simp [hc]
  have hs' : ∑ i, 5 * f i = ∑ _ : I, Fintype.card V := by
    rw [← mul_sum,hs]
    simp [I]
  exact (sum_eq_sum_iff_of_le (fun i _ => hl i)).mp hs' 0 (mem_univ _)

include tf in
theorem dominating (hdiam : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdom : ∀ C : Cycle G, ∀ x, ∃ i, G.Adj (C.v i) x)
    (hu : ∀ x y, ¬ G.Adj x y → 5 * gap G x y ≤ Fintype.card V) : Good G := by
  apply flat G tf
  intro x y hn hne
  obtain ⟨z,hxz,hyz⟩ := hdiam x y (fun he => hne (he ▸ rfl)) hn
  have hh : ∃ w, G.Adj x w ∧ ¬ G.Adj y w := by
    by_contra! h
    apply hne
    funext w
    refine propext ⟨h w,fun he => ?_⟩
    by_contra hno
    obtain ⟨u,hxu,hwu⟩ := hdiam x w (fun e => hn (e.symm ▸ he.symm)) hno
    exact G.isIndepSet_neighborSet_of_triangleFree tf y he (h u hxu) hwu.ne hwu
  obtain ⟨w,hxw,hyw⟩ := hh
  obtain ⟨v,hyv,hwv⟩ := hdiam y w (fun e => hn (e.symm ▸ hxw)) hyw
  let C : Cycle G := ⟨![x,z,y,v,w],by
    intro i
    fin_cases i
    · exact hxz
    · exact hyz.symm
    · exact hyv
    · exact hwv.symm
    · exact hxw.symm⟩
  exact on_cycle G tf C (hdom C) hu

end SparseHalf.Flat
