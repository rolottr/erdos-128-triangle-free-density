import Sparse.Campaign28.Matching

/-!
A quantitative form of the independence argument of Razborov (arXiv:2104.09406).
The partition and the use of filtered neighborhoods follow iskamag's R2
as presented in chelindos-eng, open-math-agents PR 401030. Real weights
allow a direct mixture of the two test halves and a quadratic slack factor.
-/

open Finset SimpleGraph
noncomputable section
namespace SparseHalf
variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
lemma mark_range (s : Set V) (i : V) : mark s i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mark
  split <;> norm_num

lemma mass_mark (s : Set V) : mass (mark s) = (s.ncard : ℝ) := mark_sum s

lemma mark_deg (s : Set V) (i : V) :
    deg G (mark s) i = mass (mark (G.neighborSet i ∩ s)) := by
  unfold deg mass
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> by_cases hj : j ∈ s <;>
    simp [mark, adj, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, h, hj]

lemma zero_form (s : Set V) (hs : G.IsIndepSet s) : form G (mark s) (mark s) = 0 := by
  rw [form_eq]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have h : ¬ G.Adj i j := fun he => hs hi hj he.ne he
      simp [adj, h]
    · simp [mark, hj]
  · simp [mark, hi]

lemma form_bound (s : Set V) (x : V → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, deg G x i ≤ c) : form G (mark s) x ≤ mass (mark s) * c := by
  unfold form mass
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_left (h i hi) (mark_range s i).1
  · simp [mark, hi]

def fill (s t : Set V) (p : ℝ) (i : V) := mark s i + p * mark t i

omit [Fintype V] in
lemma fill_cap (s t : Set V) (h : ∀ v ∈ t, v ∉ s) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (i : V) : fill s t p i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ t
  · simpa [fill, mark, hi, h i hi] using hp
  · simpa [fill, mark, hi] using mark_range s i

lemma fill_mass (s t : Set V) (p : ℝ) :
    mass (fill s t p) = mass (mark s) + p * mass (mark t) := by
  simp only [mass, fill, sum_add_distrib, mul_sum]

lemma fill_form (s t : Set V) (p : ℝ) (hs : G.IsIndepSet s) :
    form G (fill s t p) (fill s t p) =
      2 * p * form G (mark s) (mark t) + p^2 * form G (mark t) (mark t) := by
  have H (y : V → ℝ) : form G (fill s t p) y = form G (mark s) y + p * form G (mark t) y := by
    simp only [form, fill, sum_add_distrib, add_mul, mul_assoc, mul_sum]
  rw [H, form_swap G (mark s), H, form_swap G (mark t) (fill s t p), H,
    zero_form G s hs, form_swap G (mark t) (mark s)]
  ring

lemma all_weights_expensive (hn : ¬ Good G) (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hm : (Fintype.card V : ℝ) ≤ 2 * mass x) :
    (Fintype.card V : ℝ)^2 / 25 < form G x x := by
  have hc : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ mass x := by
    refine le_trans (Nat.cast_div_le (n := 2)) ?_
    push_cast
    linarith
  obtain ⟨s, hs, he⟩ := round_down G x hx _ hc
  by_contra! h
  apply hn
  refine ⟨s, by omega, ?_⟩
  have h' : 50 * ((G.induce s).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by linarith
  exact_mod_cast h'

lemma small_indep (hn : ¬ Good G) (s : Set V) (hs : G.IsIndepSet s) :
    2 * mass (mark s) < (Fintype.card V : ℝ) := by
  by_contra! h
  have he := all_weights_expensive G hn _ (mark_range s) h
  rw [zero_form G s hs] at he
  linarith [sq_nonneg (Fintype.card V : ℝ)]

lemma mixture {a r m p q E F D T : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (hr : p*m=r)
    (he : E ≤ a*r) (hd : E+F+D ≤ a*m)
    (h₁ : T < 2*p*E + p^2*D) (h₂ : T < 2*q*F + q^2*D) :
    T < 4*p*q*a*r := by
  calc
    T = q*(1+p)*T + p^2*T := by rw [show q = 1-p by linarith]; ring
    _ < q*(1+p)*(2*p*E+p^2*D) + p^2*(2*q*F+q^2*D) :=
      add_lt_add (mul_lt_mul_of_pos_left h₁ (by positivity)) (mul_lt_mul_of_pos_left h₂ (by positivity))
    _ = 2*p*q*E + 2*p^2*q*(E+F+D) := by rw [show q = 1-p by linarith]; ring
    _ ≤ 2*p*q*(a*r) + 2*p^2*q*(a*m) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = 4*p*q*a*r := by rw [← hr]; ring

/-- The second side comprises outside vertices with a strict majority into I. -/
def high (I : Set V) := {v | v ∉ I ∧ mass (mark I) < 2 * deg G (mark I) v}

def low (I : Set V) := {v | v ∉ I ∧ v ∉ high G I}

lemma high_indep (h : G.CliqueFree 3) (I : Set V) : G.IsIndepSet (high G I) := by
  intro i hi j hj _ hij
  have hb : deg G (mark I) i + deg G (mark I) j ≤ mass (mark I) := by
    unfold deg mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have hne : ¬ (G.Adj i w ∧ G.Adj j w) := by
      rintro ⟨hiw,hjw⟩
      exact G.isIndepSet_neighborSet_of_triangleFree h w hiw.symm hjw.symm hij.ne hij
    by_cases h1 : G.Adj i w
    · have h2 : ¬ G.Adj j w := fun hw => hne ⟨h1, hw⟩
      simp [adj, h1, h2]
    · simpa [adj, h1] using mul_le_of_le_one_left (mark_range I w).1 (adj_range G j w).2
  linarith [hi.2,hj.2]

lemma partition (I : Set V) (i : V) :
    mark I i + mark (high G I) i + mark (low G I) i = 1 := by
  by_cases h : i ∈ I
  · have hh : i ∉ high G I := fun hi => hi.1 h
    simp [mark, low, h, hh]
  · by_cases hh : i ∈ high G I <;> simp [mark, low, h, hh]

lemma partition_mass (I : Set V) :
    mass (mark I) + mass (mark (high G I)) + mass (mark (low G I)) = (Fintype.card V : ℝ) := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  simp [partition G I]

lemma partition_form (I : Set V) (hmax : ∀ s : Set V, G.IsIndepSet s → mass (mark s) ≤ mass (mark I))
    (h : G.CliqueFree 3) :
    form G (mark I) (mark (low G I)) + form G (mark (high G I)) (mark (low G I)) +
      form G (mark (low G I)) (mark (low G I)) ≤ mass (mark I) * mass (mark (low G I)) := by
  have hsum : form G (mark I) (mark (low G I)) + form G (mark (high G I)) (mark (low G I)) +
      form G (mark (low G I)) (mark (low G I)) = form G (fun _ => 1) (mark (low G I)) := by
    unfold form
    simp only [← sum_add_distrib, ← add_mul, partition]
  rw [hsum, form_swap, mul_comm]
  apply form_bound
  intro i _
  have hi := hmax (G.neighborSet i) (G.isIndepSet_neighborSet_of_triangleFree h i)
  have he : deg G (fun _ => 1) i = mass (mark (G.neighborSet i)) := by
    unfold deg mass
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j <;> simp [adj, mark, SimpleGraph.mem_neighborSet, h]
  rwa [he]

/-- If one filtered neighborhood can fill the gap, it is itself
independent. Only its edges back to I are charged. -/
lemma filtered (h : G.CliqueFree 3) (hn : ¬ Good G) (I : Set V) (hI : G.IsIndepSet I)
    (w : V) (r : ℝ) (hr : 2 * r + 2 * mass (mark I) = (Fintype.card V : ℝ))
    (hw : r ≤ deg G (mark (low G I)) w) :
    (Fintype.card V : ℝ)^2 / 25 < mass (mark I) * r := by
  let K := G.neighborSet w ∩ low G I
  have hk : G.IsIndepSet K := by
    intro i hi j hj hij
    exact G.isIndepSet_neighborSet_of_triangleFree h w hi.1 hj.1 hij
  have hd : ∀ i ∈ K, i ∉ I := fun _ hi => hi.2.1
  have he : form G (mark K) (mark I) ≤ mass (mark K) * (mass (mark I) / 2) := by
    apply form_bound
    intro i hi
    have hu : ¬ mass (mark I) < 2 * deg G (mark I) i := fun hx => hi.2.2 ⟨hi.2.1,hx⟩
    linarith
  rw [mark_deg] at hw
  change r ≤ mass (mark K) at hw
  have hrp : 0 < r := by linarith [small_indep G hn I hI]
  have hkp := hrp.trans_le hw
  let p := r / mass (mark K)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hrp.le hkp.le, (div_le_one hkp).mpr hw⟩
  have hp' : p * mass (mark K) = r := div_mul_cancel₀ _ hkp.ne'
  have hc := all_weights_expensive G hn _ (fill_cap I K hd p hp)
    (by rw [fill_mass]; linarith)
  rw [fill_form G I K p hI, zero_form G K hk, form_swap G (mark I)] at hc
  apply lt_of_lt_of_le hc
  rw [← hp']
  linarith only [mul_le_mul_of_nonneg_left he hp.1]

/-- Every maximum independent set of a counterexample has one of two
obstructions. The second bound has the extra factor 4p(1-p), which is
strictly below one when the two independent sets have unequal mass. -/
theorem dichotomy (h : G.CliqueFree 3) (hn : ¬ Good G) (I : Set V) (hI : G.IsIndepSet I)
    (hmax : ∀ s : Set V, G.IsIndepSet s → mass (mark s) ≤ mass (mark I))
    (r : ℝ) (hr : 2 * r + 2 * mass (mark I) = (Fintype.card V : ℝ)) :
    ((∃ w ∈ I, r ≤ deg G (mark (low G I)) w) ∧
      (Fintype.card V : ℝ)^2 / 25 < mass (mark I) * r) ∨
    (∃ p : ℝ, 0 < p ∧ p < 1 ∧ p * mass (mark (low G I)) = r ∧
      (Fintype.card V : ℝ)^2 / 25 < 4*p*(1-p)*mass (mark I)*r) := by
  by_cases hw : ∃ w ∈ I, r ≤ deg G (mark (low G I)) w
  · left
    refine ⟨hw, ?_⟩
    obtain ⟨w,_,hw⟩ := hw
    exact filtered G h hn I hI w r hr hw
  right
  have he : form G (mark I) (mark (low G I)) ≤ mass (mark I) * r :=
    form_bound G I _ r fun w hin => le_of_not_ge fun hh => hw ⟨w, hin, hh⟩
  have hrp : 0 < r := by linarith [small_indep G hn I hI]
  have hj := high_indep G h I
  have hpart := partition_mass G I
  let m := mass (mark (low G I))
  have hrm : r < m := by unfold m; linarith [small_indep G hn _ hj]
  have hm := hrp.trans hrm
  let p := r / m
  have hp : 0 < p := div_pos hrp hm
  have hp1 : p < 1 := (div_lt_one hm).mpr hrm
  have heq : p * mass (mark (low G I)) = r := div_mul_cancel₀ _ hm.ne'
  refine ⟨p,hp,hp1,heq,?_⟩
  have hi := all_weights_expensive G hn _
    (fill_cap I (low G I) (fun _ hz => hz.1) p ⟨hp.le,hp1.le⟩)
    (by rw [fill_mass]; linarith)
  have hj' := all_weights_expensive G hn _
    (fill_cap (high G I) (low G I) (fun _ hz => hz.2) (1-p) ⟨by linarith, by linarith⟩)
    (by rw [fill_mass]; linarith)
  rw [fill_form _ _ _ _ hI] at hi
  rw [fill_form _ _ _ _ hj] at hj'
  exact mixture hp (by linarith) (by linarith) heq he (partition_form G I hmax h) hi hj'

/-- Razborov's independence criterion directly at every finite order. -/
theorem large_independent (h : G.CliqueFree 3) (s : Set V) (hs : G.IsIndepSet s)
    (hsize : 2 * Fintype.card V ≤ 5 * s.ncard) : Good G := by
  classical
  by_contra hn
  let sets := univ.filter (fun t : Set V => G.IsIndepSet t)
  obtain ⟨I, hmem, hbest⟩ := exists_max_image sets (fun t => mass (mark t))
    ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  have hI : G.IsIndepSet I := (mem_filter.mp hmem).2
  have hmax : ∀ t : Set V, G.IsIndepSet t → mass (mark t) ≤ mass (mark I) :=
    fun t ht => hbest t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  let a := mass (mark I)
  let n : ℝ := Fintype.card V
  have ha : 2*n ≤ 5*a := by
    have h₀ : 2*n ≤ 5*mass (mark s) := by rw [mass_mark]; unfold n; exact_mod_cast hsize
    unfold a
    linarith [hmax s hs]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hsmall : 2*a < n := small_indep G hn I hI
  let r := n/2 - a
  have hcost : a*r ≤ n^2/25 := by
    unfold r
    linarith only [mul_nonneg (show 0 ≤ 5*a-2*n by linarith)
      (show 0 ≤ 10*a-n by linarith)]
  have hbad : n^2/25 < a*r := by
    rcases dichotomy G h hn I hI hmax r (by unfold r n a; ring) with
      ⟨_,hbad⟩ | ⟨p,_,_,_,hbad⟩
    · exact hbad
    · exact hbad.trans_le (by
        have hslack : 0 ≤ (2*p-1)^2 * a * r := mul_nonneg
          (mul_nonneg (sq_nonneg _) (by linarith)) (by unfold r; linarith)
        unfold a at *
        linarith only [hslack])
  exact hbad.not_ge hcost


/-- A homomorphism to KG(5,2) is specified by giving each vertex two
labels, disjoint across edges. The fibres may have arbitrary finite sizes. -/
theorem petersen_colouring (c : V → Finset (Fin 5)) (hc : ∀ i, (c i).card = 2)
    (hadj : ∀ i j, G.Adj i j → Disjoint (c i) (c j)) : Good G := by
  classical
  have ht : G.CliqueFree 3 := by
    intro s hs
    have hu : (s.biUnion c).card = ∑ i ∈ s, (c i).card := by
      apply card_biUnion
      intro i hi j hj hij
      exact hadj i j (hs.1 hi hj hij)
    have hle := card_le_univ (s.biUnion c)
    simp only [hu, hc, sum_const, smul_eq_mul, hs.2, Fintype.card_fin] at hle
    omega
  let I (a : Fin 5) : Set V := {i | a ∈ c i}
  have hi (a : Fin 5) : G.IsIndepSet (I a) := by
    intro i hi j hj _ hij
    exact disjoint_left.mp (hadj i j hij) hi hj
  have he : ∑ a, (I a).ncard = 2 * Fintype.card V := by
    have hcard (a : Fin 5) : (I a).ncard = ∑ i, if a ∈ c i then 1 else 0 := by
      rw [sum_boole, Set.ncard_eq_toFinset_card']
      congr 1
      ext i
      simp [I]
    simp_rw [hcard]
    rw [sum_comm]
    simp [hc, mul_comm]
  by_contra hn
  have hsmall (a : Fin 5) : 5 * (I a).ncard < 2 * Fintype.card V :=
    lt_of_not_ge fun hge => hn (large_independent G ht _ (hi a) hge)
  have := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun a _ => hsmall a)
  rw [← mul_sum, he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- Subgraphs of arbitrary pentagon blowups are covered too. -/
theorem pentagon_colouring (c : V → Fin 5)
    (hadj : ∀ i j, G.Adj i j → c i + 1 = c j ∨ c j + 1 = c i) : Good G := by
  let f (i : Fin 5) : Finset (Fin 5) := {i, i + 2}
  have hc : ∀ i, (f i).card = 2 := by decide
  have hd : ∀ i j : Fin 5, i + 1 = j ∨ j + 1 = i → Disjoint (f i) (f j) := by decide
  exact petersen_colouring G (fun i => f (c i)) (fun i => hc (c i))
    (fun i j h => hd _ _ (hadj i j h))

end SparseHalf
