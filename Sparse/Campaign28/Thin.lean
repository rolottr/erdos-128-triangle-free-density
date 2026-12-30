import Sparse.Campaign28.Independent

/-!
Repeated deletion of a fraction of a neighborhood. The two quadratics
allow each step to keep at least 841/1000 of the mass, even at a vertex
of unusually large weighted degree. The estimates cover both cases.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Thin
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev s : ℝ := 159 / 1000

def fits (c b a : ℝ) : Prop :=
  0 ≤ b ∧ a ≤ 1 ∧ (a+2*b)^2 ≤ 4*(2+b)*(b-(1-a)*c) ∧
  (s*a+c-b*(1-s)^2)^2 ≤ 8*s^2*a*c

lemma quad {A B C : ℝ} (ha : 0 < A) (h : B^2 ≤ 4*A*C) (d m : ℝ) :
    0 ≤ A*d^2 - B*m*d + C*m^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
  linarith only [sq_nonneg (2*A*d-B*m),mul_le_mul_of_nonneg_right h (sq_nonneg m)]

lemma vary {K d E m c b a : ℝ} (ok : fits c b a)
    (hm : 0 < m) (hk : K ≤ c*m^2)
    (he : K + 2*d^2 - a*m*d - (1-a)*c*m^2 ≤ 2*E) :
    ∃ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ p*d ≤ s*m ∧ K - 2*p*E ≤ b*(m-p*d)^2 := by
  obtain ⟨hb,_,h₁,h₂⟩ := ok
  by_cases hd : d ≤ s*m
  · refine ⟨1,by simp,by simpa using hd,?_⟩
    linarith only [he,quad (by linarith : 0 < 2+b) h₁ d m]
  have hs : 0 < s := by norm_num [s]
  have hp := (mul_pos hs hm).trans (lt_of_not_ge hd)
  let p := s*m / d
  have hc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold p; positivity,
    (div_le_one hp).mpr (le_of_not_ge hd)⟩
  have hd' : p*d = s*m := div_mul_cancel₀ _ hp.ne'
  refine ⟨p,hc,hd'.le,?_⟩
  have h₂' : (s*a+c-b*(1-s)^2)^2 ≤ 4*(2*s)*(s*a*c) := by linarith only [h₂]
  have hq := quad (by positivity : 0 < 2*s) h₂' d m
  rw [hd']
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hs hm).le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ d-s*m by linarith),
    mul_nonneg hm.le hq, congrArg (fun t => 2*t*E) hd']

lemma witness (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < mass w)
    (c a : ℝ) (ha : a ≤ 1) (hk : form G w w ≤ c * mass w ^ 2) :
    ∃ x, form G w w + 2*(deg G w x)^2 - a*mass w*deg G w x - (1-a)*c*mass w^2 ≤
      2 * deg G (fun i => w i * deg G w i) x := by
  let d := deg G w
  let z := fun i => w i * d i
  let F := form G w w
  let m := mass w
  have sumE : ∑ x, w x * deg G z x = ∑ x, w x * (d x)^2 := by
    change form G w z = _
    rw [form_swap]
    simp only [form,z,d,sq,mul_assoc]
  have sumD : ∑ x, w x * d x = F := rfl
  have sumW : ∑ x, w x = m := rfl
  by_contra! h
  have pos : ∃ x ∈ (univ : Finset V), 0 < w x := by
    by_contra! hn
    exact hm.not_ge (sum_nonpos hn)
  obtain ⟨x,hx,hp⟩ := pos
  let l := fun x => F + 2 * (d x)^2 - a*m*d x - (1-a)*c*m^2
  have hl : ∑ i, 2 * (w i * deg G z i) < ∑ i, w i * l i := by
    apply sum_lt_sum
    · intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h i).le (hw i)
    · refine ⟨x,hx,?_⟩
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (h x) hp
  have he : ∑ i, w i * l i =
      F*m + 2 * (∑ i, w i * (d i)^2) - a*m*F - (1-a)*c*m^2*m := by
    have main : ∀ i, w i * l i = F * w i + 2 * (w i * (d i)^2) -
        a*m*(w i * d i) - (1-a)*c*m^2*w i := by intro i; unfold l; ring
    simp only [main,sum_sub_distrib,sum_add_distrib,←mul_sum,sumW,sumD]
  rw [←mul_sum,sumE,he] at hl
  change F ≤ c*m^2 at hk
  linarith only [hl,mul_le_mul_of_nonneg_left hk (mul_nonneg (sub_nonneg.mpr ha) hm.le)]

lemma discard (tf : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (x : V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y : V → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ mass y = mass w - p * deg G w x ∧
      form G y y = form G w w - 2*p*deg G (fun i => w i * deg G w i) x := by
  let z := fun i => p * (adj G x i * w i)
  have hz : form G z z = 0 := by
    rw [form_eq]
    refine sum_eq_zero (fun i _ => sum_eq_zero fun j _ => ?_)
    by_cases hi : G.Adj x i
    · by_cases hj : G.Adj x j
      · have hn : ¬ G.Adj i j := fun he =>
          G.isIndepSet_neighborSet_of_triangleFree tf x hi hj he.ne he
        simp [adj,hn]
      · simp [z,adj,hj]
    · simp [z,adj,hi]
  have he : form G z w = p * deg G (fun i => w i * deg G w i) x := by
    simp only [form,deg,z,mul_sum,mul_assoc]
  refine ⟨fun i => w i - z i,?_,?_,?_⟩
  · intro i
    have hu : 0 ≤ z i := mul_nonneg hp.1 (mul_nonneg (adj_range G x i).1 (hw i).1)
    have hl : z i ≤ w i := by
      exact (mul_le_of_le_one_left (mul_nonneg (adj_range G x i).1 (hw i).1) hp.2).trans
        (mul_le_of_le_one_left (hw i).1 (adj_range G x i).2)
    exact ⟨sub_nonneg.mpr hl, (sub_le_self _ hu).trans (hw i).2⟩
  · simp only [mass,z,sum_sub_distrib,←mul_sum,deg]
  · have hh : form G z (fun i => w i - z i) = form G w z - form G z z := by
      rw [form_swap]
      simp only [form,sub_mul,sum_sub_distrib]
    rw [form_remove,hh,form_swap G w z,hz,he]
    ring

theorem step (tf : G.CliqueFree 3) {c b a : ℝ} (ok : fits c b a)
    {w : V → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hm : 0 < mass w)
    (hk : form G w w ≤ c * mass w ^ 2) :
    ∃ y : V → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ (1-s) * mass w ≤ mass y ∧
      form G y y ≤ b * mass y ^ 2 := by
  obtain ⟨x,hx⟩ := witness G w (fun i => (hw i).1) hm c a ok.2.1 hk
  obtain ⟨p,hp,hd,hc⟩ := vary ok hm hk hx
  obtain ⟨y,hy,hy',he⟩ := discard G tf hw x hp
  exact ⟨y,hy,by linarith, by rwa [he,hy']⟩

/-- A lower bound on edge density for all weighted sets of mass at least
n/(2r), in a counterexample. Ordered pairs are counted here. -/
def Floor (r b : ℝ) : Prop := ∀ w : V → ℝ, (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) →
  (Fintype.card V : ℝ) ≤ 2*r*mass w → b*mass w^2 < form G w w

lemma raise (tf : G.CliqueFree 3) {r c b a : ℝ} (hr : 0 < r)
    (ok : fits c b a) (lo : Floor G r b) (hn : 0 < (Fintype.card V : ℝ)) :
    Floor G (r*(1-s)) c := by
  intro w hw hm
  by_contra! h
  have hp : 0 < 2*(r*(1-s)) := by unfold s; positivity
  have hpos : 0 < mass w :=
    pos_of_mul_pos_right (hn.trans_le hm) hp.le
  obtain ⟨y,hy,my,ey⟩ := step G tf ok hw hpos h
  apply (lo y hy _).not_ge ey
  linarith only [hm,mul_le_mul_of_nonneg_left my hr.le]

theorem window (tf : G.CliqueFree 3) (bad : ¬Good G) :
    Floor G (1-s) (16588/100000) ∧ Floor G ((1-s)^2) (17202/100000) ∧
    Floor G ((1-s)^3) (17839/100000) ∧ Floor G ((1-s)^4) (185/1000) := by
  have hn : 0 < (Fintype.card V : ℝ) := by
    have he := small_indep G bad ∅ (by intro i hi; contradiction)
    rw [mass_mark,Set.ncard_empty] at he
    linarith
  have h₁ : fits (185/1000) (17839/100000) (370/1000) := by norm_num [fits,s]
  have h₂ : fits (17839/100000) (17202/100000) (3568/10000) := by norm_num [fits,s]
  have h₃ : fits (17202/100000) (16588/100000) (344/1000) := by norm_num [fits,s]
  have h₄ : fits (16588/100000) (4/25) (335/1000) := by norm_num [fits,s]
  have base : Floor G 1 (4/25) := by
    intro u hu hm
    by_contra! eu
    rw [mul_one] at hm
    let p := (Fintype.card V : ℝ) / (2 * mass u)
    have hmu : 0 < mass u := by linarith
    have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr hm⟩
    have hpu : 2 * (p * mass u) = (Fintype.card V : ℝ) := by unfold p; field_simp
    apply bad
    apply good_of_weight G (fun i => p * u i)
    · intro i
      exact ⟨mul_nonneg hp.1 (hu i).1, (mul_le_of_le_one_left (hu i).1 hp.2).trans (hu i).2⟩
    · rwa [mass,←mul_sum]
    · rw [form_scale]
      linarith only [mul_le_mul_of_nonneg_left eu (sq_nonneg p),congrArg (fun x : ℝ => x^2) hpu]
  have first := raise G tf (by norm_num) h₄ base hn
  rw [one_mul] at first
  have second := raise G tf (by norm_num [s]) h₃ first hn
  rw [←sq] at second
  have third := raise G tf (by norm_num [s]) h₂ second hn
  rw [← pow_succ] at third
  have fourth := raise G tf (by norm_num [s]) h₁ third hn
  rw [← pow_succ] at fourth
  exact ⟨first,second,third,fourth⟩

theorem sparse (tf : G.CliqueFree 3) (hd : 400 * G.edgeSet.ncard ≤ 37 * Fintype.card V ^ 2) :
    Good G := by
  by_contra bad
  let w := mark (Set.univ : Set V)
  have hw : mass w = (Fintype.card V : ℝ) := by
    rw [mass_mark,Set.ncard_univ,Nat.card_eq_fintype_card]
  have h₀ : form G w w ≤ 185/1000 * mass w ^ 2 := by
    have hc : 400 * (G.edgeSet.ncard : ℝ) ≤ 37 * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hd
    rw [hw]
    have hsum : form G w w = 2 * (G.edgeSet.ncard : ℝ) := by
      have hb : ∀ i, deg G w i = (G.degree i : ℝ) := by
        intro i
        rw [← G.card_neighborFinset_eq_degree]
        have he : G.neighborFinset i = univ.filter (G.Adj i) := by ext; simp
        rw [he,deg]
        simp [adj,w,mark,sum_boole]
      have hh := G.sum_degrees_eq_twice_card_edges
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset,form]
      simp only [hb,w,mark,Set.mem_univ,ite_true,one_mul]
      exact_mod_cast hh
    linarith
  have hm : (Fintype.card V : ℝ) ≤ 2 * (1-s)^4 * mass w := by
    rw [hw]
    unfold s
    linarith [show (0 : ℝ) ≤ Fintype.card V by positivity]
  exact ((window G tf bad).2.2.2 w (mark_range _) hm).not_ge h₀

end SparseHalf.Thin
