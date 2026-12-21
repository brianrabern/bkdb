import Fractional.Reed

/-!
# Local weighted fractional Reed inequality

At each step use maximum-cardinality independent sets of the currently
active vertices, weighted by the product of the **original** demands.
For a fixed active vertex v, group these sets according to their part
outside the closed neighbourhood of v. If one vertex must be added to
such a part, the possible choices form a clique containing v. The
clique bound controls this group's contribution. All other groups
already supply two units in the closed neighbourhood per unit of cost.

Charge v at a fixed rate a(v) for its own coverage, in addition to one
unit per vertex covered in its closed neighbourhood. Each step reduces
this total demand by at least twice its cost at every active vertex.
-/

open Finset
namespace FractionalNine

namespace Reed
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A X : Finset V} {F : Finset (Finset V)} {n : ℕ} {w a r : V → ℚ} {v : V}

def mass (w : V → ℚ) (S : Finset V) := ∏ x ∈ S, w x

def part (w : V → ℚ) (S : Finset V) (x : V) := if x ∈ S then mass w S else 0

def rate (w : V → ℚ) (F : Finset (Finset V)) (x : V) := ∑ S ∈ F, part w S x

structure MaxFam (G : SimpleGraph V) (A : Finset V) (F : Finset (Finset V)) (n : ℕ) : Prop where
  ne : F.Nonempty
  mem : ∀ S : Finset V, S ∈ F ↔ S ⊆ A ∧ G.IsIndepSet ↑S ∧ S.card = n
  bound : ∀ S : Finset V, S ⊆ A → G.IsIndepSet ↑S → S.card ≤ n

omit [DecidableRel G.Adj] [Fintype V] in
lemma exists_maxFam (G : SimpleGraph V) (A : Finset V) :
    ∃ F n, MaxFam G A F n := by
  classical
  let U := A.powerset.filter (fun S : Finset V => G.IsIndepSet ↑S)
  have e : ∀ S : Finset V, S ∈ U ↔ S ⊆ A ∧ G.IsIndepSet ↑S := by
    intro S
    simp [U]
  have he : U.Nonempty := ⟨∅,(e ∅).mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := U.exists_max_image card he
  refine ⟨U.filter (fun T => T.card = S.card), S.card, ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩,
    fun T => ?_,fun T hT hi => hmax T ((e T).mpr ⟨hT,hi⟩)⟩
  rw [mem_filter,e,and_assoc]

omit [DecidableRel G.Adj] [Fintype V] [DecidableEq V] in
lemma mass_nonneg (hw : ∀ x, 0 ≤ w x) (S : Finset V) : 0 ≤ mass w S :=
  prod_nonneg fun _ _ => hw _

omit [DecidableRel G.Adj] [Fintype V] in
lemma insert_stable {S : Finset V} (hi : G.IsIndepSet ↑S)
    (hn : ∀ x ∈ S, ¬ G.Adj v x) : G.IsIndepSet ↑(insert v S) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl|hxS <;> rcases mem_insert.mp hy with rfl|hyS
  · exact fun e => e.ne rfl
  · exact hn y hyS
  · exact fun e => hn x hxS e.symm
  · exact hi hxS hyS hxy

/-- If exactly one vertex is needed to complete X, all its possible
completions form a clique and include v. -/
lemma one_place (hf : MaxFam G A F n) (hv : v ∈ A) (hs : X ⊆ A)
    (hi : G.IsIndepSet ↑X) (hj : Disjoint X (closed G v)) (hn : X.card+1 = n)
    (hk : ∀ C : Finset V, v ∈ C → G.IsClique C → (∑ x ∈ C, w x) ≤ a v * w v) :
    let B := F.filter (fun S => S \ closed G v = X)
    ∃ C : Finset V, v ∈ C ∧ (∑ x ∈ C, w x) ≤ a v * w v ∧
      (insert v X) ∈ B ∧ (∑ S ∈ B, mass w S) = (∑ x ∈ C, w x) * mass w X := by
  classical
  let N := closed G v
  let C := N.filter (fun x => x ∈ A ∧ ∀ z ∈ X, ¬ G.Adj x z)
  have hmem : ∀ x ∈ C, x ∉ X := fun x hx h => disjoint_left.mp hj h (mem_filter.mp hx).1
  have hsub : ∀ x ∈ C, insert x X ⊆ A :=
    fun x hx => insert_subset (mem_filter.mp hx).2.1 hs
  have hstable : ∀ x ∈ C, G.IsIndepSet ↑(insert x X) :=
    fun x hx => insert_stable hi (mem_filter.mp hx).2.2
  have hvC : v ∈ C := mem_filter.mpr ⟨mem_insert_self _ _,hv,fun x hx e =>
    disjoint_left.mp hj hx (mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr e)))⟩
  have hcl : G.IsClique C := by
    intro x hx y hy hxy
    by_contra h
    have hs' : G.IsIndepSet ↑(insert x (insert y X)) := by
      apply insert_stable (hstable y hy)
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact h
      · exact (mem_filter.mp hx).2.2 z hz
    have hc := hf.bound _ (insert_subset (mem_filter.mp hx).2.1 (hsub y hy)) hs'
    rw [card_insert_of_notMem (by simp [hxy,hmem x hx]), card_insert_of_notMem (hmem y hy)] at hc
    omega
  let B := F.filter (fun S => S \ N = X)
  have hB : ∀ x ∈ C, insert x X ∈ B := by
    intro x hx
    refine mem_filter.mpr ⟨(hf.mem _).mpr ⟨hsub x hx,hstable x hx,by
      rw [card_insert_of_notMem (hmem x hx),hn]⟩,?_⟩
    ext z
    simp only [mem_sdiff,mem_insert]
    have hxn := (mem_filter.mp hx).1
    have hzn : z ∈ X → z ∉ N := fun h => disjoint_left.mp hj h
    grind
  refine ⟨C,hvC,hk C hvC hcl,hB v hvC,?_⟩
  rw [sum_mul]
  symm
  refine sum_bij (fun x _ => insert x X) hB ?_ ?_ ?_
  · intro x hx y _ he
    exact (mem_insert.mp (show x ∈ insert y X from he ▸ mem_insert_self x X)).resolve_right (hmem x hx)
  · intro S hS
    obtain ⟨hm,he⟩ := mem_filter.mp hS
    obtain ⟨hs',hi',hc⟩ := (hf.mem S).mp hm
    have hd := card_sdiff_add_card_inter S N
    change S \ N = X at he
    rw [he] at hd
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (S ∩ N).card = 1 by omega)
    obtain ⟨hxS,hxN⟩ := mem_inter.mp (show x ∈ S ∩ N by rw [hx]; simp)
    have hxC : x ∈ C := by
      refine mem_filter.mpr ⟨hxN,hs' hxS,?_⟩
      intro z hz hz'
      have hzS : z ∈ S := (mem_sdiff.mp (show z ∈ S \ N by rwa [he])).1
      exact hi' hxS hzS hz'.ne hz'
    refine ⟨x,hxC,?_⟩
    have h := sdiff_union_inter S N
    rw [he,hx,union_comm,singleton_union] at h
    exact h
  · intro x hx
    exact (prod_insert (f := w) (hmem x hx)).symm

/-- Local inequality within one fibre of maximum independent sets. -/
lemma fibre (hf : MaxFam G A F n) (hv : v ∈ A)
    (hw : ∀ x, 0 ≤ w x) (ha : 0 ≤ a v)
    (hk : ∀ C : Finset V, v ∈ C → G.IsClique C → (∑ x ∈ C, w x) ≤ a v * w v)
    (hX : X ∈ F.image (fun S => S \ closed G v)) :
    let N := closed G v
    let B := F.filter (fun S => S \ N = X)
    (∑ S ∈ B, 2*mass w S) ≤
      ∑ S ∈ B, ((S ∩ N).card * mass w S + a v * part w S v) := by
  let N := closed G v
  let B := F.filter (fun S => S \ N = X)
  obtain ⟨S,hS,he⟩ := mem_image.mp hX
  obtain ⟨hs,hi,_⟩ := (hf.mem _).mp hS
  have hx : X ⊆ S := by rw [← he]; exact sdiff_subset
  have hsub := hx.trans hs
  have hix : G.IsIndepSet ↑X := hi.mono (by exact_mod_cast hx)
  have hd : Disjoint X N := by rw [← he]; exact disjoint_sdiff.symm
  have hvN : v ∈ N := mem_insert_self _ _
  have hvX := disjoint_right.mp hd hvN
  have ht : X.card + 1 ≤ n := by
    have h := hf.bound (insert v X) (insert_subset hv hsub)
      (insert_stable hix (fun x h e => disjoint_left.mp hd h
        (mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr e)))))
    rwa [card_insert_of_notMem hvX] at h
  have hcard (T) (hT : T ∈ B) : X.card + (T ∩ N).card = n := by
    obtain ⟨hm,he'⟩ := mem_filter.mp hT
    rw [← he',card_sdiff_add_card_inter,((hf.mem _).mp hm).2.2]
  have hp (T : Finset V) : 0 ≤ part w T v := by
    unfold part
    split
    · exact mass_nonneg hw _
    · exact le_rfl
  change (∑ T ∈ B, 2*mass w T) ≤ ∑ T ∈ B, ((T ∩ N).card * mass w T + a v * part w T v)
  by_cases h : X.card+1 = n
  · obtain ⟨C,_,hc,hvB,heq⟩ := one_place hf hv hsub hix hd h hk
    have hcost : ∑ T ∈ B, mass w T ≤ a v * ∑ T ∈ B, part w T v := by
      calc
        _ = (∑ x ∈ C, w x) * mass w X := heq
        _ ≤ a v * w v * mass w X := mul_le_mul_of_nonneg_right hc (mass_nonneg hw X)
        _ = a v * part w (insert v X) v := by
          rw [part,ite_eq_left (mem_insert_self v X),mass,mass,prod_insert hvX,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (fun T _ => hp T) hvB) ha
    have hterm : (∑ T ∈ B, (T ∩ N).card * mass w T) = ∑ T ∈ B, mass w T := by
      refine sum_congr rfl fun T hT => ?_
      have := hcard T hT
      simp [show (T ∩ N).card = 1 by omega]
    rw [sum_add_distrib,hterm,← mul_sum,← mul_sum]
    linarith only [hcost]
  refine sum_le_sum fun T hT => ?_
  have := hcard T hT
  have hle : (2 : ℚ) ≤ (T ∩ N).card := by exact_mod_cast (show 2 ≤ (T ∩ N).card by omega)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hle (mass_nonneg hw T))
    (mul_nonneg ha (hp T))

lemma local_bound (hf : MaxFam G A F n) (hv : v ∈ A)
    (hw : ∀ x, 0 ≤ w x) (ha : 0 ≤ a v)
    (hk : ∀ C : Finset V, v ∈ C → G.IsClique C → (∑ x ∈ C, w x) ≤ a v * w v) :
    2 * ∑ S ∈ F, mass w S ≤
      (∑ x ∈ closed G v, rate w F x) + a v * rate w F v := by
  let N := closed G v
  let f := fun S : Finset V => S \ N
  have h := sum_le_sum (s := F.image f) (fun X hX => fibre hf hv hw ha hk hX)
  have hm : ∀ S ∈ F, f S ∈ F.image f := fun _ h => mem_image_of_mem f h
  change (∑ X ∈ F.image f, ∑ S ∈ F with f S = X, 2*mass w S) ≤
    ∑ X ∈ F.image f, ∑ S ∈ F with f S = X, ((S ∩ N).card * mass w S + a v * part w S v) at h
  rw [sum_fiberwise_of_maps_to hm,sum_fiberwise_of_maps_to hm,sum_add_distrib,
    ← mul_sum,← mul_sum] at h
  unfold rate
  rw [sum_comm (s := closed G v)]
  refine h.trans_eq (congrArg (· + a v * ∑ S ∈ F, part w S v) ?_)
  refine sum_congr rfl fun S _ => ?_
  unfold part
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm]

omit [DecidableRel G.Adj] [Fintype V] in
lemma rate_nonneg (hw : ∀ x, 0 ≤ w x) (F : Finset (Finset V)) (x : V) :
    0 ≤ rate w F x := by
  apply sum_nonneg
  intro S hS
  unfold part
  split
  · exact mass_nonneg hw _
  · exact le_rfl

omit [DecidableRel G.Adj] [Fintype V] in
lemma advance (hf : MaxFam G A F n) (hne : A.Nonempty)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x ∈ A, 0 < w x)
    (hr : ∀ x, 0 ≤ r x) (hA : ∀ x, x ∈ A ↔ 0 < r x) :
    ∃ t : ℚ, 0 < t ∧ (∀ x, t * rate w F x ≤ r x) ∧ ∃ x ∈ A, t * rate w F x = r x := by
  let P := A.filter (fun x => 0 < rate w F x)
  have hP : P.Nonempty := by
    obtain ⟨S,hS⟩ := hf.ne
    obtain ⟨hs,_,hc⟩ := (hf.mem _).mp hS
    obtain ⟨u,hu⟩ := hne
    have h1 := hf.bound {u} (singleton_subset_iff.mpr hu) (by simp)
    rw [card_singleton] at h1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    refine ⟨x,mem_filter.mpr ⟨hs hx,?_⟩⟩
    unfold rate
    apply sum_pos'
    · intro T _
      unfold part
      split
      · exact mass_nonneg hw _
      · exact le_rfl
    refine ⟨S,hS,?_⟩
    rw [part,ite_eq_left hx]
    exact prod_pos fun y hy => hp y (hs hy)
  obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun y => r y / rate w F y) hP
  obtain ⟨hxA,hneg⟩ := mem_filter.mp hx
  refine ⟨r x / rate w F x, div_pos ((hA x).mp hxA) hneg,?_,
    x,hxA,div_mul_cancel₀ _ hneg.ne'⟩
  intro y
  by_cases hz : rate w F y = 0
  · rw [hz,mul_zero]; exact hr _
  have hyn : 0 < rate w F y := lt_of_le_of_ne (rate_nonneg hw F y) (Ne.symm hz)
  have hy : y ∈ A := by
    by_contra h
    apply hz
    exact sum_eq_zero fun S hS => ite_eq_right (fun h' => h (((hf.mem _).mp hS).1 h'))
  exact (le_div_iff₀ hyn).mp (hmin y (mem_filter.mpr ⟨hy,hyn⟩))

omit [DecidableRel G.Adj] [Fintype V] in
lemma combine (hf : MaxFam G A F n) (hw : ∀ x, 0 ≤ w x)
    {t c : ℚ} (ht : 0 ≤ t)
    (hc : Covers G (c - t * ∑ S ∈ F, mass w S) (fun x => r x - t * rate w F x)) :
    Covers G c r := by
  obtain ⟨I,iI,S,p,hi,hp,hs,hcov⟩ := hc
  refine ⟨I ⊕ ↥F, inferInstance, Sum.elim S Subtype.val, Sum.elim p (fun T => t * mass w T),
    ?_,?_,?_,?_⟩
  · rintro (i|T)
    · exact hi i
    · exact ((hf.mem _).mp T.property).2.1
  · rintro (i|T)
    · exact hp i
    · exact mul_nonneg ht (mass_nonneg hw _)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum,
      sum_coe_sort]
    linarith
  intro x
  have eq : (∑ T : ↥F, if x ∈ T.val then t * mass w T else 0) = t * rate w F x := by
    rw [rate, ← sum_coe_sort F (fun T => part w T x), mul_sum]
    refine sum_congr rfl fun T _ => ?_
    unfold part
    split <;> simp
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  erw [eq]
  exact sub_le_iff_le_add.mp (hcov x)

/-- Spend until a vertex is satisfied, then recurse on a strictly
smaller active set with the same weight function w and charges a. -/
lemma cover (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x)
    (hp : ∀ x ∈ A, 0 < w x)
    (hk : ∀ v ∈ A, ∀ C : Finset V, v ∈ C → G.IsClique C → (∑ x ∈ C, w x) ≤ a v * w v)
    (hr : ∀ x, 0 ≤ r x) (hA : ∀ x, x ∈ A ↔ 0 < r x)
    {c : ℚ} (hc : 0 ≤ c)
    (hb : ∀ v ∈ A, (∑ x ∈ closed G v, r x) + a v * r v ≤ 2*c) : Covers G c r := by
  induction A using Finset.strongInduction generalizing r c with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · refine ⟨Empty, inferInstance, fun _ => ∅, fun _ => 0, by simp, by simp, by simpa, ?_⟩
      intro x
      simpa using (le_of_not_gt (fun h => notMem_empty x ((hA x).mpr h)) : r x ≤ 0)
    obtain ⟨F,n,hf⟩ := exists_maxFam G A
    obtain ⟨t,ht,hle,z,hz,hze⟩ := advance hf hne hw hp hr hA
    let r' := fun x => r x - t * rate w F x
    let c' := c - t * ∑ S ∈ F, mass w S
    let A' := A.filter (fun x => 0 < r' x)
    have hsub : A' ⊆ A := filter_subset _ _
    have hlt : A' ⊂ A := (ssubset_iff_of_subset hsub).mpr ⟨z,hz,by simp [A',r',hze]⟩
    have hr' : ∀ x, 0 ≤ r' x := fun x => sub_nonneg.mpr (hle x)
    have hA' (x) : x ∈ A' ↔ 0 < r' x := by
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨(hA x).mpr (lt_of_lt_of_le h
        (sub_le_self _ (mul_nonneg ht.le (rate_nonneg hw _ _)))),h⟩⟩
    have hb' (v) (hv : v ∈ A) : (∑ x ∈ closed G v, r' x) + a v * r' v ≤ 2*c' := by
      have h := mul_le_mul_of_nonneg_left (local_bound hf hv hw (ha v) (hk v hv)) ht.le
      unfold r' c'
      rw [sum_sub_distrib,← mul_sum]
      linarith only [h,hb v hv]
    have hc' : 0 ≤ c' := by
      have hz' := add_nonneg (sum_nonneg (s := closed G z) (fun x _ => hr' x)) (mul_nonneg (ha z) (hr' z))
      linarith only [hb' z hz,hz']
    exact combine hf hw ht.le (ih A' hlt (fun x h => hp x (hsub h))
      (fun x h => hk x (hsub h)) hr' hA' hc' (fun x h => hb' x (hsub h)))

end Reed

/-- A direct proof of the weighted local fractional Reed bound for
rational demands, using finite weighted families of colour classes. -/
theorem weightedReed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : WeightedReed G := by
  intro w c hw hc h
  let A := univ.filter (fun x => 0 < w x)
  let a := fun v => (2*c - ∑ x ∈ closed G v, w x) / w v
  have ha (v) : 0 ≤ a v := by
    have hs := h v {v} (mem_singleton_self _) (by simp)
    rw [sum_singleton] at hs
    exact div_nonneg (by linarith only [hs,hw v]) (hw v)
  have he (v) (hv : v ∈ A) : a v * w v = 2*c - ∑ x ∈ closed G v, w x :=
    div_mul_cancel₀ _ (mem_filter.mp hv).2.ne'
  refine Reed.cover (A := A) hw ha (fun x h' => (mem_filter.mp h').2) ?_ hw
    (fun x => by simp [A]) hc ?_
  · intro v hv C hm hcl
    rw [he v hv]
    linarith only [h v C hm hcl]
  · intro v hv
    rw [he v hv]
    linarith

end FractionalNine
