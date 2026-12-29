import FreeClass

/-! # Repairing a missing reservation

If all the rows are independent and have at least three entries, two
reservations per row can be short by one globally. Move the hole once.
Two failed attempts force three rows to contain the same two entries.
-/
namespace ThreeEdges.Borrow
open Finset SimpleGraph BK9 BK9.V3 ThreeEdges.Arrows
open scoped Classical
variable {T V : Type} [DecidableEq V] {G : SimpleGraph V} {R : T → Finset V}

/-- Two entries in the common class suffice. -/
def Hit (R : T → Finset V) (U : Finset V) (d : T) :=
  ∃ x ∈ R d, ∃ y ∈ R d, x ≠ y ∧ x ∈ U ∧ y ∈ U

structure Packs (R P : T → Finset V) : Prop where
  sub : ∀ i, P i ⊆ R i
  unique : ∀ {i j x}, x ∈ P i → x ∈ P j → i = j

def Cover (G : SimpleGraph V) (R : T → Finset V) :=
  ∃ (P : T → Finset V) (U : Finset V), Packs R P ∧
    (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) ∧
    ∀ i, Hit R U i ∨ ((P i).card = 2 ∧ Disjoint (P i) U)

variable {P : T → Finset V} {d : T} {u : V}

structure Hole (R P : T → Finset V) (d : T) (u : V) : Prop extends Packs R P where
  single : P d = {u}
  full : ∀ i, i ≠ d → (P i).card = 2

omit [DecidableEq V] in
theorem Hole.mem (h : Hole R P d u) : u ∈ P d := h.single.symm ▸ mem_singleton_self _

theorem Hole.block (h : Hole R P d u)
    (ind : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ¬G.Adj x y)
    (no : ¬Cover G R) (x : V) (a : x ∈ R d) (n : x ≠ u) :
    ∃ j, j ≠ d ∧ ∃ y, P j = {x,y} ∧ x ≠ y ∧ G.Adj u y := by
  classical
  have ux := ind d u (h.sub d h.mem) x a
  by_cases has : ∃ i, x ∈ P i
  case neg =>
    exfalso
    apply no
    refine ⟨P,{u,x},h.toPacks,?_,?_⟩
    · intro v b w c
      simp only [mem_insert,mem_singleton] at b c
      rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
        first | exact fun e => e.ne rfl | exact ux | exact fun e => ux e.symm
    intro i
    by_cases e : i = d
    · subst i
      exact .inl ⟨u,h.sub _ h.mem,x,a,n.symm,mem_insert_self ..,by simp⟩
    refine .inr ⟨h.full _ e,Finset.disjoint_left.mpr ?_⟩
    intro v b c
    rcases mem_insert.mp c with rfl|c
    · exact e (h.unique b h.mem)
    exact has ⟨i,(mem_singleton.mp c) ▸ b⟩
  obtain ⟨j,b⟩ := has
  have ne : j ≠ d := by rintro rfl; rw [h.single] at b; exact n (mem_singleton.mp b)
  obtain ⟨y,s⟩ := card_eq_one.mp (show ((P j).erase x).card = 1 by
    rw [card_erase_of_mem b,h.full _ ne])
  obtain ⟨m,t⟩ := mem_erase.mp (show y ∈ (P j).erase x by rw [s]; simp)
  refine ⟨j,ne,y,by rw [← s,insert_erase b],m.symm,?_⟩
  by_contra uy
  have xy := ind j x (h.sub j b) y (h.sub j t)
  apply no
  refine ⟨P,{u,x,y},h.toPacks,?_,?_⟩
  · intro v l w r
    simp only [mem_insert,mem_singleton] at l r
    rcases l with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;>
      first | exact fun e => e.ne rfl | assumption | exact fun e => ux e.symm
            | exact fun e => uy e.symm | exact fun e => xy e.symm
  intro i
  by_cases e : i = d
  · subst i
    exact .inl ⟨u,h.sub _ h.mem,x,a,n.symm,by simp,by simp⟩
  by_cases f : i = j
  · subst i
    exact .inl ⟨x,h.sub _ b,y,h.sub _ t,m.symm,by simp,by simp⟩
  refine .inr ⟨h.full _ e,Finset.disjoint_left.mpr ?_⟩
  intro v l r
  simp only [mem_insert,mem_singleton] at r
  rcases r with rfl|rfl|rfl
  · exact e (h.unique l h.mem)
  · exact f (h.unique l b)
  exact f (h.unique l t)

theorem Hole.move (h : Hole R P d u) {x y : V} {j : T}
    (a : x ∈ R d) (n : x ≠ u) (ne : j ≠ d) (pair : P j = {x,y}) (m : x ≠ y) :
    ∃ Q, Hole R Q j y ∧ Q d = {x,u} ∧ ∀ k, k ≠ d → k ≠ j → Q k = P k := by
  classical
  let Q := fun i => if i = d then insert x (P i) else (P i).erase x
  have eq : Q d = {x,u} := by simp [Q,h.single]
  have old (i) (e : i ≠ d) (s : i ≠ j) : Q i = P i := by
    have b : x ∈ P j := pair.symm ▸ mem_insert_self ..
    simp [Q,e,erase_eq_of_notMem (show x ∉ P i from fun t => s (h.unique t b))]
  have track (i v) (b : v ∈ Q i) : if v = x then i = d else v ∈ P i := by
    unfold Q at b
    split at b
    next e =>
      rcases mem_insert.mp b with rfl|l
      · simp [e]
      split <;> assumption
    obtain ⟨l,t⟩ := mem_erase.mp b
    simpa [l] using t
  refine ⟨Q,⟨⟨?_,?_⟩,?_,?_⟩,eq,old⟩
  · intro i v b
    have t := track i v b
    split at t
    next e => subst i; subst v; exact a
    exact h.sub _ t
  · intro i k v b c
    have l := track i v b
    have r := track k v c
    by_cases e : v = x
    · rw [ite_eq_left e] at l r
      exact l.trans r.symm
    rw [ite_eq_right e] at l r
    exact h.unique l r
  · simp [Q,ne,pair,m]
  intro i t
  by_cases e : i = d
  · rw [e,eq,card_pair n]
  rw [old i e t,h.full _ e]

variable [DecidableRel G.Adj] {H : Finset V}

omit [DecidableEq V] in
private theorem third {i : T} (large : 3 ≤ (R i).card) (x y : V) :
    ∃ v ∈ R i, v ≠ x ∧ v ≠ y := by
  by_contra! no
  have sub : R i ⊆ ({x,y} : Finset V) := by
    intro v a
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (no v a)
  have k := (card_le_card sub).trans (card_insert_le ..)
  rw [card_singleton] at k
  omega

private theorem forced (h : Hole R P d u)
    (sub : ∀ i, R i ⊆ H) (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (ind : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ¬G.Adj x y) (large : ∀ i, 3 ≤ (R i).card)
    (no : ¬Cover G R) {x y z w : V} {j k : T}
    (a : x ∈ R d) (n : x ≠ u)
    (jd : j ≠ d) (q : P j = {x,y}) (xy : x ≠ y) (uy : G.Adj u y)
    (kd : k ≠ d) (r : P k = {z,w}) (zw : z ≠ w) (uw : G.Adj u w)
    (jk : j ≠ k) : z ∈ R j := by
  classical
  obtain ⟨Q,g,s,t⟩ := h.move a n jd q xy
  have l := (t k kd jk.symm).trans r
  have ym : y ∈ P j := by rw [q];simp
  have wm : w ∈ P k := by rw [r];simp
  have yh := sub j (h.sub _ ym)
  have wh := sub k (h.sub _ wm)
  have uh := sub d (h.sub _ h.mem)
  have yw := join _ yh _ wh _ uh (by rintro rfl; exact jk (h.unique ym wm)) uy.symm uw.symm
  obtain ⟨v,b,vx,vy⟩ := third (large j) x y
  obtain ⟨i,_,o,p,vo,yo⟩ := g.block ind no v b vy
  have om : o ∈ Q i := by rw [p];simp
  have oh := sub i (g.sub _ om)
  have eq : ({u,w} : Finset V) = anchors G H y :=
    eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨uh,uy.symm⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨wh,yw⟩))) ((two _ yh).trans (card_pair uw.ne).ge)
  have e : o ∈ ({u,w} : Finset V) := eq.symm ▸ mem_anchors.mpr ⟨oh,yo⟩
  have vm : v ∈ Q i := by rw [p];simp
  rcases mem_insert.mp e with e|e
  · subst o
    have id := g.unique om (show u ∈ Q d by rw [s];simp)
    rw [id,s] at vm
    simp [vx,vo] at vm
  have ow := mem_singleton.mp e
  subst o
  have ik := g.unique om (show w ∈ Q k by rw [l];simp)
  rw [ik,l] at vm
  have vz := (mem_insert.mp vm).resolve_right (fun t => vo (mem_singleton.mp t))
  exact vz ▸ b

/-- One unfilled slot can always be repaired. -/
theorem repair (h : Hole R P d u)
    (sub : ∀ i, R i ⊆ H) (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (ind : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ¬G.Adj x y) (large : ∀ i, 3 ≤ (R i).card) :
    Cover G R := by
  classical
  by_contra no
  obtain ⟨x,a,n,_⟩ := third (large d) u u
  obtain ⟨z,b,m,zx⟩ := third (large d) u x
  obtain ⟨j,jd,y,q,xy,uy⟩ := h.block ind no x a n
  obtain ⟨k,kd,w,r,zw,uw⟩ := h.block ind no z b m
  have jk : j ≠ k := by
    rintro rfl
    have zm : z ∈ P j := by rw [r];simp
    rw [q] at zm
    have zy := mem_singleton.mp ((mem_insert.mp zm).resolve_left zx)
    exact ind d _ (h.sub d h.mem) _ b (zy.symm ▸ uy)
  have zj := forced h sub two join ind large no a n jd q xy uy kd r zw uw jk
  have xk := forced h sub two join ind large no b m kd r zw uw jd q xy uy jk.symm
  have xm : x ∈ P j := by rw [q];simp
  have zm : z ∈ P k := by rw [r];simp
  apply no
  refine ⟨P,{x,z},h.toPacks,?_,?_⟩
  · have inc : ({x,z} : Finset V) ⊆ R d := insert_subset a (singleton_subset_iff.mpr b)
    exact fun i l v t => ind d i (inc l) v (inc t)
  intro i
  have hit (l : x ∈ R i) (t : z ∈ R i) : Hit R {x,z} i := ⟨x,l,z,t,zx.symm,by simp,by simp⟩
  by_cases id : i = d
  · subst i; exact .inl (hit a b)
  by_cases ij : i = j
  · subst i; exact .inl (hit (h.sub _ xm) zj)
  by_cases ik : i = k
  · subst i; exact .inl (hit xk (h.sub _ zm))
  refine .inr ⟨h.full i id,Finset.disjoint_left.mpr ?_⟩
  intro v l t
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact ij (h.unique l xm)
  exact ik (h.unique l zm)

/-- Use one universal dummy in Hall's theorem. -/
theorem almost [Finite T] (sub : ∀ i, R i ⊆ H) (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (ind : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ¬G.Adj x y) (large : ∀ i, 3 ≤ (R i).card)
    (hall : ∀ A : Finset T, 2 * A.card ≤ (A.biUnion R).card + 1) : Cover G R := by
  classical
  let B := fun e : T × Bool => insert (none : Option V) ((R e.1).image some)
  have count (A : Finset (T × Bool)) : A.card ≤ (A.biUnion B).card := by
    rcases A.eq_empty_or_nonempty with rfl|⟨j,jh⟩
    · simp
    let C := A.image Prod.fst
    have s : A ⊆ C ×ˢ (univ : Finset Bool) :=
      fun e h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩
    have t := card_le_card s
    rw [card_product,card_univ,Fintype.card_bool,mul_comm] at t
    have inc : insert (none : Option V) ((C.biUnion R).image some) ⊆ A.biUnion B := by
      apply insert_subset (mem_biUnion.mpr ⟨j,jh,mem_insert_self ..⟩)
      intro x a
      obtain ⟨v,h,rfl⟩ := mem_image.mp a
      obtain ⟨i,b,k⟩ := mem_biUnion.mp h
      obtain ⟨e,u,rfl⟩ := mem_image.mp b
      exact mem_biUnion.mpr ⟨e,u,mem_insert_of_mem (mem_image_of_mem _ k)⟩
    apply le_trans _ (card_le_card inc)
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V)]
    exact t.trans (hall C)
  obtain ⟨f,inj,pick⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp count
  let P := fun i => (R i).filter fun x => ∃ b, f (i,b) = some x
  have pack : Packs R P := by
    refine ⟨fun _ => filter_subset ..,?_⟩
    intro i j x a b
    obtain ⟨v,u⟩ := (mem_filter.mp a).2
    obtain ⟨w,t⟩ := (mem_filter.mp b).2
    exact congrArg Prod.fst (inj (u.trans t.symm))
  have mem (i b x) (e : f (i,b) = some x) : x ∈ P i := by
    refine mem_filter.mpr ⟨?_,b,e⟩
    have t := pick (i,b)
    rw [e] at t
    obtain ⟨y,h,k⟩ := mem_image.mp ((mem_insert.mp t).resolve_left (by simp))
    exact Option.some.inj k ▸ h
  have full (i) (ok : ∀ b, f (i,b) ≠ none) : (P i).card = 2 := by
    obtain ⟨x,a⟩ := Option.ne_none_iff_exists'.mp (ok false)
    obtain ⟨y,b⟩ := Option.ne_none_iff_exists'.mp (ok true)
    refine card_eq_two.mpr ⟨x,y,?_,Subset.antisymm ?_
      (insert_subset (mem _ _ _ a) (singleton_subset_iff.mpr (mem _ _ _ b)))⟩
    · rintro rfl
      exact Bool.false_ne_true (congrArg Prod.snd (inj (a.trans b.symm)))
    intro v l
    obtain ⟨m,h⟩ := (mem_filter.mp l).2
    cases m
    · exact mem_insert.mpr (.inl (Option.some.inj (h.symm.trans a)))
    exact mem_insert_of_mem (mem_singleton.mpr (Option.some.inj (h.symm.trans b)))
  by_cases hole : ∃ d b, f (d,b) = none
  case neg =>
    push Not at hole
    exact ⟨P,∅,pack,by simp,fun i => .inr ⟨full i (hole i),by simp⟩⟩
  obtain ⟨d,b,k⟩ := hole
  have n : f (d,!b) ≠ none := by
    intro e
    have z : (!b) = b := congrArg Prod.snd (inj (e.trans k.symm))
    cases b <;> contradiction
  obtain ⟨u,l⟩ := Option.ne_none_iff_exists'.mp n
  apply repair (P := P) (d := d) (u := u) _ sub two join ind large
  refine ⟨pack,eq_singleton_iff_unique_mem.mpr ⟨mem _ _ _ l,?_⟩,?_⟩
  · intro x a
    obtain ⟨v,h⟩ := (mem_filter.mp a).2
    by_cases e : v = b
    · rw [e,k] at h; contradiction
    have eq : v = !b := by cases v <;> cases b <;> first | rfl | exact (e rfl).elim
    rw [eq,l] at h
    exact (Option.some.inj h).symm
  exact fun i ne => full _ (fun v e => ne (congrArg Prod.fst (inj (e.trans k.symm))))

end ThreeEdges.Borrow
