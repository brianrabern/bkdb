import Seven.Overlap

/-! Ordinary moves in the cases of no six-clique or several six-cliques. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

omit [DecidableRel G.Adj] in
theorem hits_all (a : A ⊆ J) (c : G.IsNClique 6 A) (h : y ∈ removable G J 5) :
    y ∈ A := by
  by_contra n
  have hm : A ⊆ J.erase y := fun v hv => mem_erase.mpr ⟨by grind,a hv⟩
  obtain ⟨w,r,t⟩ := (mem_removable.mp h).2
  have f : Set.MapsTo w A (range 5) := fun v hv => mem_range.mpr (r _ (hm hv))
  have i : Set.InjOn w A := by
    intro v hv u hu eq
    by_contra ne
    exact t v (hm hv) u (hm hu) (c.isClique hv hu ne) eq
  have := card_le_card_of_injOn w f i
  rw [card_range,c.card_eq] at this
  omega

omit [DecidableRel G.Adj] in
theorem six_size (a : G.IsNClique 6 A) (b : G.IsNClique 6 B) (ne : A ≠ B) :
    7 ≤ (A ∪ B).card := by
  by_contra! h
  have sa := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
    (by rw [a.card_eq]; omega)
  have sb := eq_of_subset_of_card_le (subset_union_right (s₁ := A) (s₂ := B))
    (by rw [b.card_eq]; omega)
  exact ne (sa.trans sb.symm)

theorem cores (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ removable G J 5) (d : ∀ v ∈ J, degIn G J v ≤ 6) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ A ∩ B ⊆ removable G J 5 ∧
      ∀ v ∈ A ∩ B, degIn G J v = 6 ∧ anchors G J v ⊆ A ∪ B := by
  have ya := hits_all sa a hy
  have yb := hits_all sb b hy
  have l := ov A B a b (fun h => disjoint_left.mp h ya yb)
  have cap := six_removable bad hy (d _ (mem_removable.mp hy).1) sa a
  have notsub : ¬ A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (by rw [a.card_eq,b.card_eq]))
  obtain ⟨x,xa,xb⟩ := not_subset.mp notsub
  have xn : x ∈ A \ removable G J 5 :=
    mem_sdiff.mpr ⟨xa,fun h => xb (hits_all sb b h)⟩
  refine ⟨l,mem_inter.mpr ⟨ya,yb⟩,?_,?_⟩
  · intro v hv
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    by_contra no
    exact xb ((card_le_one.mp cap _ (mem_sdiff.mpr ⟨va,no⟩) _ xn) ▸ vb)
  intro v hv
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  have sub : (A ∪ B).erase v ⊆ anchors G J v := by
    intro u hu
    obtain ⟨h,hm⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨union_subset sa sb hm,(mem_union.mp hm).elim
      (fun e => a.isClique va e h.symm) (fun e => b.isClique vb e h.symm)⟩
  have lt : 6 ≤ ((A ∪ B).erase v).card := by
    rw [card_erase_of_mem (mem_union_left B va)]
    have := six_size a b ne
    omega
  have hi := d _ (sa va)
  have eq := eq_of_subset_of_card_le sub (hi.trans lt)
  exact ⟨hi.antisymm (lt.trans (card_le_card sub)),eq ▸ erase_subset ..⟩

omit [DecidableRel G.Adj] in
theorem clear_multi (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (hz : z ∈ A ∩ B)
    (n : Nodes G (J.erase z) X) : Disjoint (A ∪ B) (cut X) := by
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨Q,q,vq⟩ := mem_biUnion.mp h
  obtain ⟨_,cq,K,k,u,t⟩ := n _ q
  have ab : Hit A B := fun e => disjoint_left.mp e za zb
  have ak : Hit A K := by
    rcases mem_union.mp hv with h|h
    · exact fun e => disjoint_left.mp e h (u vq)
    exact ov.parts A B K a b k ab (fun e => disjoint_left.mp e h (u vq))
  have bk := ov.parts B A K b a k (fun e => ab e.symm) ak
  have s : (A ∪ B).erase z ⊆ Q := by
    intro w hw
    obtain ⟨wz,m⟩ := mem_erase.mp hw
    have e := mem_erase.mpr ⟨wz,union_subset sa sb m⟩
    exact (mem_union.mp m).elim (fun p => t A a ak (mem_inter.mpr ⟨p,e⟩))
      (fun p => t B b bk (mem_inter.mpr ⟨p,e⟩))
  have := card_le_card s
  rw [cq.card_eq,card_erase_of_mem (mem_union_left B za)] at this
  have := six_size a b ne
  omega

variable [Fintype V]

theorem Kernel.swap (k : Kernel G J L) (ov : Overlap G) (m : Best G (J.erase y) X)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) (hz : z ∈ highs G L) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧
      degIn G (cut X) z = 0 := by
  obtain ⟨Y,n⟩ := marks_exists G (J.erase z)
  obtain ⟨r,e,f⟩ := k.full hz
  have dj := k.miss_marks (mem_highs.mp hz).1 n
  have yl := (mem_removable.mp (k.restrict (mem_removable.mpr ⟨hy,m.split.1.1⟩))).1
  have s := full_swap m.split hy h z r
  refine m.preserves hy (mem_removable.mp r).1 (k.deg _ hy) e s ov n
    (disjoint_left.mp dj yl) (miss_deg fun v hv g => ?_)
  exact disjoint_right.mp dj hv (f _ (mem_erase.mp (n.nodes.sub hv)).2 g)

theorem multi_swap (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : ∀ v ∈ J, degIn G J v ≤ 6) (m : Best G (J.erase y) X) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ ∀ z ∈ A ∩ B,
      Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨l,yi,t,p⟩ := cores ov a b sa sb ne bad (mem_removable.mpr ⟨hy,m.split.1.1⟩) d
  refine ⟨l,yi,fun v hv => ?_⟩
  obtain ⟨Y,n⟩ := marks_exists G (J.erase v)
  have dj := clear_multi ov a b sa sb ne hv n.nodes
  obtain ⟨e,u⟩ := p _ hv
  have h0 := miss_deg (G := G) (A := cut Y) (z := v) (fun w hw g =>
    disjoint_right.mp dj hw (u (mem_anchors.mpr ⟨(mem_erase.mp (n.nodes.sub hw)).2,g⟩)))
  have swap := full_swap m.split hy h v (t hv)
  have res := m.preserves hy (sa (mem_inter.mp hv).1) (d _ hy) e swap ov n
    (disjoint_left.mp dj (mem_union_left _ (mem_inter.mp yi).1)) h0
  exact ⟨res.1,e,res.2.2.2⟩
end BK9.Reverse

/-! A single exchange statement covering every local configuration.
The two alternatives are a clique and a minimal obstruction. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L Q P E : Finset V} {y z : V} {X Y : Finset (Finset V)}

theorem UniqueSix.whole (a : UniqueSix G J Q) (ov : Overlap G) : Whole G J Q := by
  refine ⟨a,ov.parts,fun K c h x hx => ?_⟩
  obtain ⟨xk,xj⟩ := mem_inter.mp hx
  by_contra no
  have m := ov _ _ c a.six h
  have s := insert_subset xk (inter_subset_left (s₂ := Q))
  have he := card_le_card s
  rw [card_insert_of_notMem (by simp [no]),c.card_eq] at he
  have eq := eq_of_subset_of_card_le s (by
    rw [card_insert_of_notMem (by simp [no]),c.card_eq]; omega)
  have sub : K ⊆ J := eq ▸ insert_subset xj (inter_subset_right.trans a.sub)
  exact no ((a.uniq _ sub c) ▸ xk)

/-- Either a least lifting obstruction with its full set of highs,
or at least three members of one six-clique, including the omission. -/
def Menu (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (y : V) (E : Finset V) :=
  (∃ L, Kernel G J L ∧ E = highs G L) ∨
  ∃ Q ⊆ J, G.IsNClique 6 Q ∧ E ⊆ Q ∧ y ∈ E ∧ 3 ≤ E.card

theorem Menu.large (m : Menu G J y E) : 3 ≤ E.card := by
  rcases m with ⟨L,k,rfl⟩|⟨_,_,_,_,_,c⟩
  · exact k.high_count
  exact c

theorem Menu.sub (m : Menu G J y E) : E ⊆ J := by
  rcases m with ⟨L,k,rfl⟩|⟨_,s,_,u,_,_⟩
  · exact fun v hv => k.sub (mem_highs.mp hv).1
  exact u.trans s

variable [Fintype V]

structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (E : Finset V) : Prop where
  menu : Menu G J y E
  full : degIn G J y = 6
  miss : degIn G (cut X) y = 0
  options : ∀ z ∈ E, Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0

structure Marked (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (Q E : Finset V) (Z : Finset (Finset V)) : Prop where
  whole : Whole G J Q
  present : y ∈ Q
  others : Nodes G (J \ Q) Z
  marks : X = insert (Q.erase y) Z
  sub : E ⊆ Q
  self : y ∈ E
  many : 2 ≤ E.card
  alt : E = Q ∨ ∀ v ∈ E, degIn G J v = 6
  moves : ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)

theorem Best.moves (m : Best G (J.erase y) X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ E, Ordinary G J y X E) ∨ ∃ Q E Z, Marked G J y X Q E Z := by
  have ov := g.overlap f
  have bad := m.split.1.not_five g h
  have d : ∀ v ∈ insert y (J.erase y), degIn G (insert y (J.erase y)) v ≤ 6 :=
    fun _ hv => m.split.delta g h hv
  rw [insert_erase hy] at bad d
  have r := mem_removable.mpr ⟨hy,m.split.1.1⟩
  by_cases six : ∃ Q ⊆ J, G.IsNClique 6 Q
  · obtain ⟨Q,s,c⟩ := six
    have yq := hits_all s c r
    by_cases unique : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
    · have col : ColOn G (J \ Q) 5 := m.split.1.1.mono (Whole.subErase yq)
      have a := UniqueSix.whole ⟨s,c,unique,d,col⟩ ov
      rcases a.moves m g yq h with ⟨Z,n,eq,E,t,e,l,u,w⟩ | ⟨_,E,t,e,l,w⟩
      · exact .inr ⟨Q,E,Z,a,yq,n,eq,t,e,l,u,w⟩
      exact .inl ⟨E,.inr ⟨Q,s,c,t,e,l⟩,(w y e).2.1,(w y e).2.2,w⟩
    push Not at unique
    obtain ⟨R,u,b,ne⟩ := unique
    obtain ⟨l,e,w⟩ := multi_swap ov b c u s ne bad hy h d m
    exact .inl ⟨R ∩ Q,.inr ⟨Q,s,c,inter_subset_right,e,by omega⟩,(w y e).2.1,(w y e).2.2,w⟩
  push Not at six
  obtain ⟨L,k⟩ := kernel_exists bad d ⟨y,r⟩ six
  obtain ⟨v,hv,_⟩ := k.high_fork
  have w := k.swap ov m hy h hv
  refine .inl ⟨highs G L,.inl ⟨L,k,rfl⟩,w.2.1,w.2.2.1,fun u hu => ?_⟩
  have l := k.swap ov m hy h hu
  exact ⟨l.1,(k.full hu).2.1,l.2.2.2⟩

end BK9.Reverse

/-! Core members of a six-clique. At most one member is a tip. -/
open Finset
namespace BK9.Reverse
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {Q R K P D : Finset V} {x y z : V} {X : Finset (Finset V)}

noncomputable def core (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact Q.filter fun x => ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R

omit [DecidableEq V] in
theorem in_core : x ∈ core G Q ↔ x ∈ Q ∧ ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem core_sub (G : SimpleGraph V) (Q : Finset V) : core G Q ⊆ Q :=
  fun _ h => (in_core.mp h).1

theorem Overlap.rest (ov : Overlap G) (c : G.IsNClique 6 Q)
    (b : G.IsNClique 6 R) (h : Hit R Q) (hx : x ∈ Q) (n : x ∉ R) :
    Q.erase x ⊆ R := by
  have e := ov _ _ b c h
  have u : R ∩ Q ⊆ Q.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨by rintro rfl; exact n (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
  have a := eq_of_subset_of_card_le u (by rw [card_erase_of_mem hx,c.card_eq]; exact e)
  exact a ▸ inter_subset_left

theorem Overlap.tip (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : (Q \ core G Q).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xq,n⟩ := mem_sdiff.mp hx
  obtain ⟨yq,m⟩ := mem_sdiff.mp hy
  simp only [in_core,xq,yq,true_and] at n m
  push Not at n m
  obtain ⟨R,r,h,xr⟩ := n
  obtain ⟨K,k,g,yk⟩ := m
  by_contra ne
  have a := ov.rest c r h xq xr
  have b := ov.rest c k g yq yk
  have e := ov _ _ r k (ov.parts _ _ _ r c k h (fun e => g e.symm))
  have sub : R ∩ K ⊆ (Q.erase x).erase y := by
    intro t ht
    obtain ⟨tr,tk⟩ := mem_inter.mp ht
    refine mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr
      ⟨by rintro rfl; contradiction,?_⟩⟩
    by_contra tq
    refine f (insert t Q) (c.insert fun u hu => ?_)
    have tu : t ≠ u := by rintro rfl; contradiction
    by_cases ux : u = x
    · subst u
      exact k.isClique tk (b (mem_erase.mpr ⟨ne,xq⟩)) tu
    exact r.isClique tr (a (mem_erase.mpr ⟨ux,hu⟩)) tu
  have d := e.trans (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,yq⟩),card_erase_of_mem xq,c.card_eq] at d
  contradiction

theorem Overlap.core_count (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : 5 ≤ (core G Q).card := by
  have := ov.tip f c
  have := card_sdiff_add_card_eq_card (core_sub G Q)
  have := c.card_eq
  omega

def Ambiguous (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ Q R, G.IsNClique 6 Q ∧ G.IsNClique 6 R ∧ Q ≠ R ∧ P ⊆ Q ∧ P ⊆ R

theorem Overlap.unique (ov : Overlap G) (c : G.IsNClique 6 Q) (hx : x ∈ Q) :
    ¬ Ambiguous G (Q.erase x) ↔ x ∈ core G Q := by
  have t : ∀ R, G.IsNClique 6 R → Q.erase x ⊆ R → x ∈ core G Q → Q = R := by
    intro R r s a
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase x).card by
      rw [card_erase_of_mem hx,c.card_eq]; decide)
    have b := (in_core.mp a).2 R r (fun e => disjoint_left.mp e (s hv) (mem_erase.mp hv).2)
    have u := insert_subset b s
    rw [insert_erase hx] at u
    exact eq_of_subset_of_card_le u (by rw [c.card_eq,r.card_eq])
  constructor
  · intro h
    refine in_core.mpr ⟨hx,fun R r hr => ?_⟩
    by_contra n
    exact h ⟨Q,R,c,r,by rintro rfl; contradiction,erase_subset ..,ov.rest c r hr hx n⟩
  · rintro a ⟨R,K,r,k,ne,s,u⟩
    exact ne ((t R r s a).symm.trans (t K k u a))

theorem Node.seen (ov : Overlap G) [DecidableRel G.Adj] (n : Node G D P)
    (c : G.IsNClique 6 Q) (h : Hit P Q) (hx : x ∈ Q) (hn : x ∉ D) :
    4 ≤ degIn G P x := by
  obtain ⟨s,b,K,k,t,_⟩ := n
  have u := ov K Q k c (fun e => h (e.mono_left t))
  have v := card_le_card (union_subset t (inter_subset_left (s₂ := Q)))
  rw [k.card_eq] at v
  have w := card_union_add_card_inter P (K ∩ Q)
  rw [b.card_eq] at w
  refine le_trans (show 4 ≤ (P ∩ (K ∩ Q)).card by omega) (card_le_card ?_)
  intro y hy
  obtain ⟨p,m⟩ := mem_inter.mp hy
  exact mem_anchors.mpr ⟨p,c.isClique hx (mem_inter.mp m).2
    (by rintro rfl; exact hn (s p))⟩

end BK9.Reverse

/-! Eliminate transient ambiguities by one additional minimum over Best
splits, before considering a terminal component. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

noncomputable def ambiguities (G : SimpleGraph V) (X : Finset (Finset V)) : ℕ := by
  classical
  exact (X.filter (Ambiguous G)).card

omit [DecidableRel G.Adj] in
theorem ambiguity (G : SimpleGraph V) (h : P ∉ Z) :
    ambiguities G (insert P Z) = ambiguities G Z + if @decide (Ambiguous G P)
      (Classical.propDecidable _) then 1 else 0 := by
  classical
  by_cases a : Ambiguous G P
  · simp [ambiguities,filter_insert,a,h]
  simp [ambiguities,filter_insert,a]

variable [Fintype V]

structure Stable (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Best G D X where
  least : ∀ D' X', Best G D' X' → ambiguities G X ≤ ambiguities G X'

theorem Minimum.stable (g : Minimum G) : ∃ D X, Stable G D X := by
  classical
  obtain ⟨D,X,h⟩ := g.best
  let S := (univ : Finset (Finset V × Finset (Finset V))).filter
    (fun p => Best G p.1 p.2)
  have t : (D,X) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨A,Y⟩,a,b⟩ := exists_min_image S (fun p => ambiguities G p.2) ⟨_,t⟩
  exact ⟨A,Y,(mem_filter.mp a).2,fun D X h => b (D,X) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem Stable.stays (s : Stable G D X) (b : Best G J X) : Stable G J X :=
  ⟨b,s.least⟩

theorem Marked.node (a : Marked G J y X Q E Z) : Q.erase y ∈ X :=
  a.marks ▸ mem_insert_self ..

theorem Marked.can (a : Marked G J y X Q E Z) (ov : Overlap G) (f : G.CliqueFree 7) :
    (E ∩ core G Q).Nonempty := by
  have l := card_le_card (union_subset a.sub (core_sub G Q))
  rw [a.whole.six.card_eq] at l
  have := ov.core_count f a.whole.six
  have := a.many
  have := card_union_add_card_inter E (core G Q)
  exact card_pos.mp (by omega)

theorem Marked.core_move (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (hz : z ∈ E ∩ core G Q) :
    y ∈ core G Q ∧ Stable G (J.erase z) (insert (Q.erase z) Z) := by
  classical
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  have b := a.moves _ ze
  have t := s.least _ _ b
  have fn := a.whole.fresh (a.sub ze) a.others
  have fy := a.whole.fresh a.present a.others
  have no := (ov.unique a.whole.six (a.sub ze)).mpr zc
  rw [a.marks,ambiguity G fy,ambiguity G fn] at t
  simp only [no,decide_false,Bool.false_eq_true,↓reduceIte,add_zero] at t
  have cy : ¬ Ambiguous G (Q.erase y) := by
    intro p
    simp [p] at t
  refine ⟨(ov.unique a.whole.six a.present).mp cy,b,fun D Y m => ?_⟩
  have e := s.least _ _ m
  rw [a.marks,ambiguity G fy] at e
  rw [ambiguity G fn]
  simpa [no,cy] using e

theorem Marked.is_core (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : y ∈ core G Q := by
  obtain ⟨z,hz⟩ := a.can ov f
  exact (a.core_move s ov hz).1

theorem Best.detect (b : Best G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (c : G.IsNClique 6 Q) (yq : y ∈ Q)
    (p : P ∈ X) (t : Hit P Q) :
    ∃ R E Z, Marked G (insert y D) y X R E Z ∧ R.erase y = P := by
  have ov := g.overlap f
  have y0 := mem_compl.mp (mem_removable.mp hy).1
  have b' : Best G ((insert y D).erase y) X := by rwa [erase_insert y0]
  have hy' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert y0]
  rcases b'.moves g f (mem_insert_self ..) hy' with ⟨E,o⟩|⟨R,E,Z,a⟩
  · have k := Node.seen ov (b.marks.nodes P p) c t yq y0
    have h : P ⊆ cut X := fun _ hv => mem_biUnion.mpr ⟨P,p,hv⟩
    have := k.trans (degIn_mono h y)
    have := o.miss
    omega
  refine ⟨R,E,Z,a,?_⟩
  obtain ⟨_,pc,K,k,u,_⟩ := b.marks.nodes P p
  have kr := ov.parts K Q R k c a.whole.six (fun d => t (d.mono_left u))
    (fun d => disjoint_left.mp d yq a.present)
  have h := ov K R k a.whole.six kr
  have l := card_le_card (union_subset u (inter_subset_left (s₂ := R)))
  rw [k.card_eq] at l
  have e := card_union_add_card_inter P (K ∩ R)
  rw [pc.card_eq] at e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ (K ∩ R)).card by omega)
  obtain ⟨xp,xkr⟩ := mem_inter.mp hx
  have ne : x ≠ y := by rintro rfl; exact y0 ((b.marks.nodes _ p).1 xp)
  exact b.marks.nodes.uniqueAt (mem_erase.mpr ⟨ne,(mem_inter.mp xkr).2⟩) a.node p xp

end BK9.Reverse

/-! A moving mark has a unique fixed six-clique. If the release is
restricted, all members are cores and the omission has degree three. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

def Fixed (G : SimpleGraph V) (Q : Finset V) (X : Finset (Finset V)) : Prop :=
  G.IsNClique 6 Q ∧ ∃ y ∈ core G Q, Q.erase y ∈ X

omit [Fintype V] [DecidableRel G.Adj] in
theorem Fixed.eq (a : Fixed G Q X) (b : Fixed G R X) (ov : Overlap G)
    (n : Nodes G D X) (h : Hit Q R) : Q = R := by
  obtain ⟨c,x,u,p⟩ := a
  obtain ⟨d,y,v,r⟩ := b
  have xq := core_sub _ _ u
  have yr := core_sub _ _ v
  have s := ov _ _ c d h
  have l := card_union_add_card_inter Q R
  rw [c.card_eq,d.card_eq] at l
  have le := card_le_card (union_subset_union (erase_subset x Q) (erase_subset y R))
  have t := card_union_add_card_inter (Q.erase x) (R.erase y)
  rw [(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at t
  have e := (n _ p).unique (n _ r) (fun dj => by
    rw [card_union_of_disjoint dj,(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at le
    omega)
  by_contra ne
  exact (ov.unique c xq).mpr u ⟨Q,R,c,d,ne,erase_subset ..,e ▸ erase_subset ..⟩

theorem Marked.fixed (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : Fixed G Q X :=
  ⟨a.whole.six,y,a.is_core s ov f,a.node⟩

theorem Fixed.detect (a : Fixed G Q X) (s : Stable G D X)
    (g : Minimum G) (f : G.CliqueFree 7) (c : G.IsNClique 6 R) (h : Hit Q R)
    (yr : y ∈ R) (hy : y ∈ removable G Dᶜ 3) :
    ∃ E Z, Marked G (insert y D) y X Q E Z := by
  have ov := g.overlap f
  obtain ⟨x,t,p⟩ := a.2
  have h' : Hit (Q.erase x) R := by
    intro dj
    have e := card_le_card (union_subset_union (erase_subset x Q) (Subset.refl R))
    rw [card_union_of_disjoint dj,(unique_minus a.1 (core_sub _ _ t)).card_eq,c.card_eq] at e
    have k := card_union_add_card_inter Q R
    rw [a.1.card_eq,c.card_eq] at k
    have := ov _ _ a.1 c h
    omega
  obtain ⟨W,E,Z,m,e⟩ := s.toBest.detect g f hy c yr p h'
  have eq : Q = W := by
    by_contra ne
    exact (ov.unique a.1 (core_sub _ _ t)).mpr t
      ⟨Q,W,a.1,m.whole.six,ne,erase_subset ..,e ▸ erase_subset ..⟩
  exact ⟨E,Z,eq ▸ m⟩

theorem Marked.pure (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G (J.erase y)ᶜ y = 3) : core G Q = Q := by
  have ov := g.overlap f
  have yc := a.is_core s ov f
  apply Subset.antisymm (core_sub ..)
  intro u hu
  refine in_core.mpr ⟨hu,fun R c h => ?_⟩
  by_contra no
  have nr : ¬ R ⊆ Q := by
    intro sr
    have e := eq_of_subset_of_card_le sr (by rw [c.card_eq,a.whole.six.card_eq])
    exact no (e ▸ hu)
  obtain ⟨v,vr,vq⟩ := not_subset.mp nr
  have yr := (in_core.mp yc).2 R c h
  have vj : v ∉ J := fun m => vq (a.whole.trace R c h (mem_inter.mpr ⟨vr,m⟩))
  have vH := mem_compl.mpr (show v ∉ J.erase y by simp [vj])
  have rem := low_propagates (s.split.1.not_three g) hy d.le vH
    (c.isClique yr vr (by rintro rfl; exact vq a.present))
  obtain ⟨_,_,m⟩ := (a.fixed s ov f).detect s g f c (fun e => h e.symm) vr rem
  exact vq m.present

theorem Marked.release (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3) :
    y ∈ E ∩ core G Q ∧ 2 ≤ (E ∩ core G Q).card ∧
    (E = Q ∨ degIn G (J.erase y)ᶜ y = 3) ∧
    ∀ v ∈ E ∩ core G Q, Stable G (J.erase v) (insert (Q.erase v) Z) := by
  have ov := g.overlap f
  refine ⟨mem_inter.mpr ⟨a.self,a.is_core s ov f⟩,?_,?_,fun v hv => (a.core_move s ov hv).2⟩
  · rcases a.alt with eq|h
    · rw [eq,inter_eq_right.mpr (core_sub ..)]
      exact le_trans (by decide : 2 ≤ 5) (ov.core_count f a.whole.six)
    have e := s.toBest.charge g hy (h y a.self)
    rw [a.pure s g f hy e,inter_eq_left.mpr a.sub]
    exact a.many
  exact a.alt.imp_right fun w => s.toBest.charge g hy (w y a.self)

end BK9.Reverse
