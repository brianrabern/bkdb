import HighSeven.Pivot

/-! ## CoreMenu -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

open BK9.F.Parts
variable [Fintype V]
def AllKeys (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∃ P, Piece G P ∧ Q ⊆ keys G P

noncomputable def count (G : SimpleGraph V) (X : Finset (Finset V)) : ℕ := by
  classical exact (X.filter (AllKeys G)).card

structure Stable (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Best G D X where
  least : ∀ E Y, Best G E Y → count G X ≤ count G Y

theorem stable_exists (g : Minimum G) : ∃ D X, Stable G D X := by
  classical
  obtain ⟨D,X,h⟩ := best_exists g
  let S := (univ : Finset (Finset V × Finset (Finset V))).filter
    (fun p => Best G p.1 p.2)
  have t : (D,X) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨A,Y⟩,a,b⟩ := exists_min_image S (fun p => count G p.2) ⟨_,t⟩
  exact ⟨A,Y,(mem_filter.mp a).2,fun D X h => b (D,X) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem Stable.stays (s : Stable G D X) (b : Best G J X) : Stable G J X :=
  ⟨b,s.least⟩

theorem key_test (g : Minimum G) (c : G.IsNClique 6 Q) (i : y ∈ Q) :
    AllKeys G (Q.erase y) ↔ Q \ keys G (part G Q) ⊆ {y} := by
  constructor
  · rintro ⟨P,p,s⟩
    obtain ⟨j,k⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [(unique_minus c i).card_eq];decide)
    have e := p.six_eq g c (fun d => disjoint_left.mp d (mem_erase.mp k).2 (mem_keys.mp (s k)).1)
    rw [e]
    intro v h
    obtain ⟨q,n⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr (by_contra fun a => n (s (mem_erase.mpr ⟨a,q⟩)))
  intro s
  refine ⟨_,⟨Q,c,rfl⟩,fun v h => ?_⟩
  obtain ⟨n,q⟩ := mem_erase.mp h
  exact by_contra fun b => n (mem_singleton.mp (s (mem_sdiff.mpr ⟨q,b⟩)))

theorem Marked.core_count (a : Marked G J y X Q E Z) (g : Minimum G) :
    2 ≤ (E ∩ keys G (part G Q)).card ∧
    (E = Q → 5 ≤ (E ∩ keys G (part G Q)).card) := by
  have c := a.whole.six
  have p : Piece G (part G Q) := ⟨Q,c,rfl⟩
  have n := p.one g (Parts.self c) (fun _ x _ y => c.isClique x y)
  have := (card_le_card (sdiff_subset_sdiff a.sub (Subset.refl (keys G (part G Q))))).trans n
  have := card_sdiff_add_card_inter E (keys G (part G Q))
  have := a.many
  have := c.card_eq
  exact ⟨by omega,fun e => by have := congrArg Finset.card e;omega⟩

theorem Marked.core_move (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (hz : z ∈ E ∩ keys G (part G Q)) :
    y ∈ keys G (part G Q) ∧ Stable G (J.erase z) (insert (Q.erase z) Z) := by
  classical
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  have b := a.moves _ ze
  have t := s.least _ _ b
  have fn := a.whole.fresh (a.sub ze) a.others
  have fy := a.whole.fresh a.present a.others
  have c := a.whole.six
  have p : Piece G (part G Q) := ⟨Q,c,rfl⟩
  have n := p.one g (Parts.self c) (fun _ x _ y => c.isClique x y)
  have inc : AllKeys G (Q.erase z) → AllKeys G (Q.erase y) := by
    rw [key_test g c (a.sub ze),key_test g c a.present]
    intro u i h
    exact ((mem_sdiff.mp h).2 ((mem_singleton.mp (u h)).symm ▸ zc)).elim
  have co : count G (insert (Q.erase z) Z) ≤ count G X := by
    rw [a.marks]
    by_cases u : AllKeys G (Q.erase z)
    · simp [count,filter_insert,u,inc u,fy,fn]
    by_cases v : AllKeys G (Q.erase y) <;> simp [count,filter_insert,u,v,fy]
  refine ⟨?_,b,fun _ _ k => co.trans (s.least _ _ k)⟩
  by_contra no
  have miss := mem_sdiff.mpr ⟨a.present,no⟩
  have u := (key_test g c a.present).mpr (fun i h => mem_singleton.mpr (card_le_one.mp n i h _ miss))
  have v : ¬ AllKeys G (Q.erase z) := fun k =>
    no ((mem_singleton.mp ((key_test g c (a.sub ze)).mp k miss)).symm ▸ zc)
  rw [a.marks] at t
  simp [count,filter_insert,u,v,fy] at t
end BK9.F.Credit

end

/-! ## Stance -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

open BK9.F.Parts
variable [Fintype V]

def Same (G : SimpleGraph V) (X Y : Finset (Finset V)) :=
  ∀ P, Group G X P ↔ Group G Y P

omit [DecidableRel G.Adj] in
theorem Same.member (t : Same G X Y) (v : V) : Belongs G X v ↔ Belongs G Y v :=
  exists_congr fun P => and_congr_left' (t P)

theorem Marked.group (a : Marked G J y X Q E Z) (m : Minimum G) : Group G X (part G Q) := by
  rw [a.marks,group_add m a.whole.six a.present]
  exact .inl rfl

theorem Marked.same (a : Marked G J y X Q E Z) (m : Minimum G) (k : z ∈ Q) :
    Same G X (insert (Q.erase z) Z) := by
  intro P
  rw [a.marks,group_add m a.whole.six a.present,group_add m a.whole.six k]

theorem Marked.is_core (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (m : Minimum G) : y ∈ keys G (part G Q) := by
  obtain ⟨z,t⟩ := card_pos.mp (show 0 < (E ∩ keys G (part G Q)).card from
    lt_of_lt_of_le (by decide) (a.core_count m).1)
  exact (a.core_move s m t).1

theorem Ordinary.away (o : Ordinary G J y X E)
    (s : Stable G (J.erase y) X) (m : Minimum G) : ¬ Belongs G X y := by
  intro t
  have := t.near m s.marks.nodes (notMem_erase _ _)
  have := o.miss
  omega

theorem Ordinary.swap (o : Ordinary G J y X E)
    (s : Stable G (J.erase y) X) (m : Minimum G) (hy : y ∈ J)
    (h : y ∈ removable G (J.erase y)ᶜ 3) (t : z ∈ E) :
    Stable G (J.erase z) X ∧ z ∈ removable G (J.erase z)ᶜ 3 ∧ ¬ Belongs G X z ∧
      degIn G (J.erase z)ᶜ z = 3 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨b,f,d⟩ := o.options _ t
  have r := new_rem h hy (o.menu.sub t)
  refine ⟨s.stays b,r,?_,b.charge m r f,d⟩
  intro k
  have := k.near m b.marks.nodes (notMem_erase _ _)
  omega

structure CoreChoices (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (y : V) (X : Finset (Finset V)) (Q E : Finset V) (Z : Finset (Finset V)) :
    Prop where
  six : G.IsNClique 6 Q
  group : Group G X (part G Q)
  sub : E ⊆ Q ∩ keys G (part G Q)
  mine : y ∈ E
  node : X = insert (Q.erase y) Z
  other : Nodes G (J \ Q) Z
  count : 2 ≤ E.card
  allOr : E = Q ∩ keys G (part G Q) ∧ 5 ≤ E.card ∨
    (∀ v ∈ E, degIn G J v = 6) ∧ (Q ⊆ keys G (part G Q) → 3 ≤ E.card)
  moves : ∀ z ∈ E, Stable G (J.erase z) (insert (Q.erase z) Z) ∧
    z ∈ removable G (J.erase z)ᶜ 3 ∧ Same G X (insert (Q.erase z) Z)
  inside : Q ⊆ J

theorem Marked.restrict (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (m : Minimum G) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    CoreChoices G J y X Q (E ∩ keys G (part G Q)) Z := by
  obtain ⟨c,k⟩ := a.core_count m
  refine ⟨a.whole.six,a.group m,inter_subset_inter a.sub Subset.rfl,
    mem_inter.mpr ⟨a.self,a.is_core s m⟩,a.marks,a.others,c,?_,?_,a.whole.sub⟩
  · rcases a.alt with eq|t
    · exact .inl ⟨by rw [eq],k eq⟩
    refine .inr ⟨fun _ u => t _ (mem_inter.mp u).1,fun u => ?_⟩
    rw [inter_eq_left.mpr (a.sub.trans u)]
    exact a.many
  intro z t
  have q := a.sub (mem_inter.mp t).1
  exact ⟨(a.core_move s m t).2,new_rem h (a.whole.sub a.present) (a.whole.sub q),a.same m q⟩

theorem Stable.exchange (s : Stable G (J.erase y) X) (m : Minimum G)
    (j : y ∈ J) (r : y ∈ removable G (J.erase y)ᶜ 3) :
    (¬ Belongs G X y ∧ degIn G (J.erase y)ᶜ y = 3 ∧ ∃ E, Ordinary G J y X E) ∨
    ∃ Q E Z, CoreChoices G J y X Q E Z := by
  rcases s.toBest.moves m j r with ⟨E,o⟩|⟨Q,E,Z,k⟩
  · exact .inl ⟨o.away s m,s.toBest.charge m r o.full,E,o⟩
  exact .inr ⟨Q,_,Z,k.restrict s m r⟩
end BK9.F.Credit

end

/-! ## Jump -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

open BK9.F.Parts
variable [Fintype V]

theorem Stable.ordinary (s : Stable G D X) (m : Minimum G)
    (r : y ∈ removable G Dᶜ 3) (n : ¬ Belongs G X y) :
    degIn G Dᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧ ∃ E, Ordinary G (insert y D) y X E := by
  have eq := erase_insert (mem_compl.mp (mem_removable.mp r).1)
  have k : Stable G ((insert y D).erase y) X := by rwa [eq]
  rcases k.exchange m (mem_insert_self ..) (by rwa [eq]) with ⟨_,d,E,o⟩|⟨Q,E,Z,a⟩
  · rw [eq] at d
    exact ⟨d,o.miss,E,o⟩
  exact (n ⟨_,a.group,(mem_keys.mp (mem_inter.mp (a.sub a.mine)).2).1⟩).elim

theorem Stable.core (s : Stable G D X) (m : Minimum G)
    (r : y ∈ removable G Dᶜ 3) (p : Group G X P) (u : y ∈ P) :
    y ∈ keys G P ∧ ∃ Q E Z, CoreChoices G (insert y D) y X Q E Z ∧ P = part G Q ∧
      P ∩ D = Q.erase y := by
  have eq := erase_insert (mem_compl.mp (mem_removable.mp r).1)
  have k : Stable G ((insert y D).erase y) X := by rwa [eq]
  rcases k.exchange m (mem_insert_self ..) (by rwa [eq]) with ⟨n,_⟩|⟨Q,E,Z,a⟩
  · exact (n ⟨_,p,u⟩).elim
  obtain ⟨q,v⟩ := mem_inter.mp (a.sub a.mine)
  have same := p.1.same a.group.1 m (fun d => disjoint_left.mp d u (mem_keys.mp v).1)
  have j : Q.erase y ∈ X := a.node ▸ mem_insert_self ..
  refine ⟨same ▸ v,Q,E,Z,a,same,identify m (s.marks.nodes _ j) p.1 ?_⟩
  rw [same]
  exact (erase_subset ..).trans (Parts.self a.six)

theorem Stable.contacts (s : Stable G D X) (m : Minimum G)
    (r : y ∈ removable G Dᶜ 3) (n : ¬ Belongs G X y)
    (p : Belongs G X v) (e : G.Adj y v) : v ∈ removable G Dᶜ 3 := by
  obtain ⟨d,k,_⟩ := s.ordinary m r n
  apply low_propagates (s.split.1.not_three m) r d.le _ e
  rw [mem_compl]
  obtain ⟨P,t,u⟩ := p
  exact fun i => miss_of_deg k _ (t.cover m s.marks.nodes u i) e

theorem CoreChoices.full (a : CoreChoices G J y X Q E Z) (s : Stable G (J.erase y) X)
    (m : Minimum G) (r : y ∈ removable G (J.erase y)ᶜ 3) (d : degIn G (J.erase y)ᶜ y ≠ 3) :
    E = Q ∩ keys G (part G Q) ∧ 5 ≤ E.card :=
  a.allOr.resolve_right fun t => d (s.toBest.charge m r (t.1 _ a.mine))
end BK9.F.Credit

end

/-! ## Tagged -/

section
/-! Isolated triangles with no contact to a fixed group. -/
open Finset
namespace BK9.F.Credit
open Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H Q R T : Finset V} {x y z : V} {X Y : Finset (Finset V)}

def Touch (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ v, Belongs G X v ∧ G.Adj x v

omit [DecidableRel G.Adj] in
theorem Same.touch (t : Same G X Y) (v : V) : Touch G X v ↔ Touch G Y v :=
  exists_congr fun p => and_congr_left' (t.member p)

omit [DecidableRel G.Adj] in
theorem Same.refl (G : SimpleGraph V) (X : Finset (Finset V)) : Same G X X :=
  fun _ => Iff.rfl

omit [DecidableRel G.Adj] in
theorem Same.trans {Z : Finset (Finset V)} (s : Same G X Y) (t : Same G Y Z) :
    Same G X Z := fun _ => (s _).trans (t _)

theorem Belongs.cover (h : Belongs G X x) (g : Minimum G)
    (n : Nodes G D X) (i : x ∈ D) : x ∈ cut X := by
  obtain ⟨_,a,v⟩ := h
  exact a.cover g n v i

structure Tag (G : SimpleGraph V) (X : Finset (Finset V)) (H T : Finset V) : Prop where
  sub : T ⊆ H
  three : G.IsNClique 3 T
  free : ∀ v ∈ T, ¬ Belongs G X v
  clear : ∀ v ∈ T, ¬ Touch G X v
  closed : ∀ v ∈ T, ∀ w ∈ H, G.Adj v w → w ∈ T

structure Clean (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset (Finset V))
    (H Q : Finset V) : Prop extends Block G H Q where
  free : ∀ v ∈ Q, ¬ Belongs G X v

omit [DecidableRel G.Adj] in
theorem Tag.groups (a : Tag G X H T) (h : Same G X Y) : Tag G Y H T :=
  ⟨a.sub,a.three,fun x hx m => a.free x hx ((h.member x).mpr m),
    fun x hx m => a.clear x hx ((h.touch x).mpr m),a.closed⟩

omit [DecidableRel G.Adj] in
theorem Tag.unique (a : Tag G X H T) (b : Tag G X H Q) (h : Hit T Q) : T = Q := by
  obtain ⟨v,hv,hq⟩ := not_disjoint_iff.mp h
  apply eq_of_subset_of_card_le _ (by rw [b.three.card_eq,a.three.card_eq])
  intro x hx
  by_cases e : v = x
  · exact e ▸ hq
  exact b.closed v hq x (a.sub hx) (a.three.isClique hv hx e)

omit [DecidableRel G.Adj] in
theorem Tag.erase (a : Tag G X H T) (n : y ∉ T) : Tag G X (H.erase y) T :=
  ⟨fun _ hx => mem_erase.mpr ⟨by grind,a.sub hx⟩,a.three,a.free,a.clear,
    fun v hv w hw => a.closed v hv w (mem_erase.mp hw).2⟩

theorem Tag.bound (a : Tag G X H T) (hx : x ∈ T) : degIn G H x ≤ 2 := by
  have h : anchors G H x ⊆ anchors G T x := fun v hv => mem_anchors.mpr
    ⟨a.closed _ hx _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2,(mem_anchors.mp hv).2⟩
  have k : degIn G H x ≤ degIn G T x := card_le_card h
  have := clique_deg a.three hx
  omega

theorem Stable.low (s : Stable G D X) (g : Minimum G)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Belongs G X y) :
    degIn G Dᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧ degIn G D y = 6 := by
  obtain ⟨_,_,_,o⟩ := s.ordinary g hy no
  have hi := o.full
  rw [degIn_insert_self] at hi
  have h := (s.split.1.feasible hy).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at h
  have := s.split.1.degree g hy
  exact ⟨by omega,o.miss,hi⟩

theorem active (b : Block G Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (no : ∀ v ∈ Q, ¬ Belongs G X v) : Active G Q := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [b.four.card_eq]; decide)
  have eq := b.mark_eq hv
  refine ⟨v,D,Dᶜ.erase v,⟨s.split.1.feasible (b.rem s.split.1 g hv),?_,?_,?_,?_⟩,eq.symm⟩
  · rw [eq,insert_erase (b.sub hv)]
    exact ⟨b.four,b.tight⟩
  · rw [eq]
    exact fun h => (s.low g (b.rem s.split.1 g h) (no _ h)).2.2
  · rw [eq]
    exact fun h => s.split.1.not_five g (b.rem s.split.1 g h)
  · rw [eq]
    exact fun x hx => mem_compl.mp (b.sub hx)

theorem Tag.avoid (a : Tag G X Dᶜ T) (h : y ∈ removable G Dᶜ 3)
    (g : Minimum G) (s : Split G D) : y ∉ T := by
  intro t
  have := a.bound t
  have := s.degree g h
  omega

theorem Tag.complete (a : Tag G X (Dᶜ.erase y) T) (h : y ∈ removable G Dᶜ 3)
    (s : Stable G D X) (g : Minimum G) (n : ¬ Tag G X Dᶜ T) :
    Clean G X Dᶜ (insert y T) := by
  have sub := a.sub.trans (erase_subset ..)
  have ex : ∃ v ∈ T, G.Adj y v := by
    by_contra! e
    refine n ⟨sub,a.three,a.free,a.clear,fun v hv w hw j => a.closed v hv w
      (mem_erase.mpr ⟨?_,hw⟩) j⟩
    rintro rfl
    exact e v hv j.symm
  obtain ⟨v,hv,e⟩ := ex
  have no : ¬ Belongs G X y := fun m => a.clear v hv ⟨y,m,e.symm⟩
  have d := (s.low g h no).1
  have bad := s.split.1.not_three g
  have rv := low_propagates bad h d.le (sub hv) e
  have all : ∀ x ∈ T, x ∈ removable G Dᶜ 3 := by
    intro x hx
    by_cases ne : v = x
    · exact ne ▸ rv
    exact low_propagates bad rv (s.low g rv (a.free _ hv)).1.le (sub hx)
      (a.three.isClique hv hx ne)
  have c : G.IsNClique 4 (insert y T) := by
    apply a.three.insert
    intro x hx
    by_contra m
    have u : anchors G Dᶜ x ⊆ anchors G (Dᶜ.erase y) x := by
      intro t ht
      obtain ⟨tH,tx⟩ := mem_anchors.mp ht
      exact mem_anchors.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact m tx.symm,tH⟩,tx⟩
    have l : degIn G Dᶜ x ≤ 2 := (card_le_card u).trans (a.bound hx)
    have := s.split.1.degree g (all x hx)
    omega
  refine ⟨⟨insert_subset (mem_removable.mp h).1 sub,c,?_⟩,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|t
    · exact d
    exact (s.low g (all _ t) (a.free _ t)).1
  intro x hx
  rcases mem_insert.mp hx with rfl|t
  · exact no
  exact a.free _ t

theorem Clean.clear (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (hx : x ∈ Q) : ¬ Touch G X x := by
  rintro ⟨v,m,e⟩
  by_cases d : v ∈ D
  · have h := s.low g (a.toBlock.rem s.split.1 g hx) (a.free _ hx)
    exact miss_of_deg h.2.1 _ (m.cover g s.marks.nodes d) e
  exact a.free _ (a.closed hx (mem_compl.mpr d) e) m

theorem Clean.tag (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (hx : x ∈ Q) : Tag G X (Dᶜ.erase x) (Q.erase x) := by
  have t : G.IsNClique 3 (Q.erase x) := by
    refine ⟨fun _ h _ k => a.four.isClique (mem_erase.mp h).2 (mem_erase.mp k).2,?_⟩
    rw [card_erase_of_mem hx,a.four.card_eq]
  exact ⟨erase_subset_erase _ a.sub,t,fun _ h => a.free _ (mem_erase.mp h).2,
    fun _ h => a.clear s g (mem_erase.mp h).2,
    fun _ h _ k e => mem_erase.mpr ⟨(mem_erase.mp k).1,a.closed (mem_erase.mp h).2
      (mem_erase.mp k).2 e⟩⟩

end BK9.F.Credit

end

/-! ## Focused -/

section
/-! The designation is a removable vertex. Whenever there is an isolated
ordinary four-clique the designation must be permitted there. -/
open Finset
namespace BK9.F.Credit
open Reverse
open K6Free

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T : Finset V} {x y z : V} {X : Finset (Finset V)} {b : Board V}

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) (y : V) : Prop where
  stable : Stable G D X
  rem : y ∈ removable G Dᶜ 3
  use : ∀ Q, Clean G X Dᶜ Q → Permitted G univ Q y

def Valid (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  Focus G b.D b.X b.y

theorem Clean.eq (a : Clean G X Dᶜ Q) (b : Clean G X Dᶜ R)
    (r : y ∈ removable G Dᶜ 3) : Q = R := by
  rw [← a.toBlock.mark_eq (a.toBlock.contains r),← b.toBlock.mark_eq (b.toBlock.contains r)]

theorem Clean.exists_focus (a : Clean G X Dᶜ Q) (s : Stable G D X)
    (g : Minimum G) (p : Permitted G univ Q y) : Focus G D X y := by
  have r := a.toBlock.rem s.split.1 g p.1
  exact ⟨s,r,fun _ b => a.eq b r ▸ p⟩

theorem Stable.focus (s : Stable G D X) (g : Minimum G) :
    ∃ y, Focus G D X y := by
  by_cases n : ∃ Q, Clean G X Dᶜ Q
  · obtain ⟨Q,a⟩ := n
    have u := active a.toBlock s g a.free
    obtain ⟨y,_,p⟩ := u.release3 g Subset.rfl (by rw [a.four.card_eq]; decide)
    exact ⟨y,a.exists_focus s g p⟩
  obtain ⟨y,h⟩ := s.split.1.2
  exact ⟨y,s,h,fun _ a => False.elim (n ⟨_,a⟩)⟩

theorem member_focus (a : Belongs G X y) (s : Stable G D X) (r : y ∈ removable G Dᶜ 3) :
    Focus G D X y :=
  ⟨s,r,fun _ b => False.elim (b.free y (b.toBlock.contains r) a)⟩

theorem Focus.choices (a : Focus G D X y) (g : Minimum G)
    (r : z ∈ removable G Dᶜ 3) (m : Belongs G X z ∨ Touch G X z) :
    (∀ T, Tag G X (Dᶜ.erase y) T ↔ Tag G X (Dᶜ.erase z) T) ∧ Focus G D X z := by
  have n : ∀ Q, ¬ Clean G X Dᶜ Q := by
    intro Q q
    have t := q.toBlock.contains r
    exact m.elim (q.free _ t) (q.clear a.stable g t)
  refine ⟨fun T => ?_,a.stable,r,fun Q q => False.elim (n Q q)⟩
  have eq (v : V) (h : v ∈ removable G Dᶜ 3) :
      Tag G X (Dᶜ.erase v) T ↔ Tag G X Dᶜ T := by
    constructor
    · intro t
      by_contra k
      exact n _ (t.complete h a.stable g k)
    exact fun t => t.erase (t.avoid h g a.stable.split.1)
  exact (eq y a.rem).trans (eq z r).symm

noncomputable def tags (G : SimpleGraph V) (X : Finset (Finset V)) (H : Finset V) := by
  classical
  exact (univ : Finset (Finset V)).filter (Tag G X H)

omit [DecidableRel G.Adj] in
theorem mem_tags : T ∈ tags G X D ↔ Tag G X D T := by
  classical
  simp [tags]

theorem Clean.tag_set (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (h : y ∈ Q) :
    tags G X (Dᶜ.erase y) = insert (Q.erase y) (tags G X Dᶜ) := by
  ext T
  rw [mem_insert,mem_tags,mem_tags]
  constructor
  · intro t
    by_cases n : Tag G X Dᶜ T
    · exact .inr n
    have r := a.toBlock.rem s.split.1 g h
    have e := (t.complete r s g n).eq a r
    have u : y ∉ T := fun m => (mem_erase.mp (t.sub m)).1 rfl
    exact .inl (by rw [← e,erase_insert u])
  rintro (rfl|k)
  · exact a.tag s g h
  exact k.erase (k.avoid (a.toBlock.rem s.split.1 g h) g s.split.1)

theorem Clean.fresh (a : Clean G X Dᶜ Q) (_h : y ∈ Q) : Q.erase y ∉ tags G X Dᶜ := by
  intro t
  have m := mem_tags.mp t
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [m.three.card_eq]; decide)
  have := m.bound hx
  have := a.tight _ (mem_erase.mp hx).2
  omega

end BK9.F.Credit

end

/-! ## Ledgers -/

section
/-! Unused triangles have weight |V| + 1. Once used, a triangle has a
well-defined support. Its weight can only decrease upon a new use. -/
open Finset
namespace BK9.F.Credit
open Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S T W D R : Finset V} {x y z : V} {X : Finset (Finset V)} {b c d : Board V}

def Present (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (S : Finset V) :=
  ∃ T ∈ tags G b.X b.U, Label G T S

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  ∑ T ∈ tags G b.X b.U, weight G T

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Prop where
  focus : Focus G b.D b.X b.y
  least : ∀ c, Valid G c → total G b ≤ total G c

structure Align (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) : Prop where
  groups : Same G b.X c.X
  labels : ∀ S, Present G b S ↔ Present G c S

theorem Align.refl (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Align G b b :=
  ⟨Same.refl _ _,fun _ => Iff.rfl⟩

theorem Align.trans (a : Align G b c) (e : Align G c d) : Align G b d :=
  ⟨a.groups.trans e.groups,fun S => (a.labels S).trans (e.labels S)⟩

theorem ready_exists (g : Minimum G) : ∃ b, Ready G b := by
  classical
  obtain ⟨D,X,s⟩ := stable_exists g
  obtain ⟨y,r⟩ := s.focus g
  let A := univ.filter (Valid G)
  have t : Board.mk D X y ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
  obtain ⟨b,h,m⟩ := exists_min_image A (total G) ⟨_,t⟩
  exact ⟨b,(mem_filter.mp h).2,fun c v => m c (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

theorem Ready.equal (a : Ready G b) (v : Valid G c) (e : total G b = total G c) :
    Ready G c :=
  ⟨v,fun x h => e ▸ a.least x h⟩

theorem Ready.transfer (a : Ready G b) (v : Valid G c)
    (s : Same G b.X c.X) (e : tags G b.X b.U = tags G c.X c.U) :
    Ready G c ∧ Align G b c := by
  refine ⟨a.equal v (by unfold total; rw [e]),s,fun T => ?_⟩
  unfold Present
  rw [e]

theorem Ready.change (a : Ready G b) (g : Minimum G)
    (r : z ∈ removable G b.H 3) (t : Belongs G b.X z ∨ Touch G b.X z) :
    Ready G ⟨b.D,b.X,z⟩ ∧ Align G b ⟨b.D,b.X,z⟩ := by
  obtain ⟨e,w⟩ := a.focus.choices g r t
  refine a.transfer w (Same.refl _ _) ?_
  ext T
  rw [mem_tags,mem_tags]
  exact e T

theorem Ready.off (a : Ready G b) (g : Minimum G)
    (s : Stable G D b.X) (r : z ∈ removable G Dᶜ 3) (m : b.U = Dᶜ.erase z)
    (q : Clean G b.X Dᶜ Q) (h : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Ready G ⟨D,b.X,x⟩ ∧ Align G b ⟨D,b.X,x⟩ := by
  have c := active q.toBlock s g q.free
  have zq := q.toBlock.contains r
  have yq := h.1
  have v : Valid G ⟨D,b.X,x⟩ := q.exists_focus s g h
  have w : Label G (Q.erase x) (roof G Q) := ⟨Q,x,c,h,rfl,rfl⟩
  let n := ∑ T ∈ tags G b.X Dᶜ, weight G T
  have old : total G b = weight G (Q.erase z) + n := by
    rw [total,m,q.tag_set s g zq,sum_insert (q.fresh zq)]
  have new : total G ⟨D,b.X,x⟩ = (roof G Q).card + n := by
    change (∑ T ∈ tags G b.X (Dᶜ.erase x), weight G T) = _
    rw [q.tag_set s g yq,sum_insert (q.fresh yq),w.weight_eq g]
  have l := a.least _ v
  obtain ⟨le,rw'⟩ := c.weight_le g (erase_subset z Q)
  have u := rw' (by omega)
  refine ⟨u,a.equal v (by omega),Same.refl _ _,fun S => ?_⟩
  change (∃ T ∈ tags G b.X b.U, Label G T S) ↔
    (∃ T ∈ tags G b.X (Dᶜ.erase x), Label G T S)
  rw [m,q.tag_set s g zq,q.tag_set s g yq]
  simp only [exists_mem_insert]
  exact or_congr ⟨fun t => u.unique t g ▸ w,fun t => w.unique t g ▸ u⟩ Iff.rfl

end BK9.F.Credit

end

/-! ## Repoint -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Watches (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) :=
  Belongs G X x ∨ Touch G X x

/-- Single exchanges and the simultaneous changes from A043. Vertices of
isolated switched triangles may change outside the watched positions. -/
structure Step (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) (y z : V) : Prop where
  target : Ready G c
  agree : Align G b c
  fromH : y ∈ removable G b.H 3
  toH : z ∈ removable G c.H 3
  same : ∀ x, Watches G b.X x → (x ∈ b.H.erase y ↔ x ∈ c.H.erase z)
  near : ∀ x ∈ b.H.erase y, x ∈ c.H.erase z → Touch G b.X x →
    ∀ v, G.Adj x v → (v ∈ b.H.erase y ↔ v ∈ c.H.erase z)
  kind : Belongs G b.X y ↔ Belongs G c.X z

theorem single (t : Ready G c) (k : Align G b c) (u : y ∈ removable G b.H 3)
    (r : z ∈ removable G c.H 3) (e : b.H.erase y = c.H.erase z)
    (h : Belongs G b.X y ↔ Belongs G c.X z) : Step G b c y z :=
  ⟨t,k,u,r,fun _ _ => by rw [e],fun _ _ _ _ _ _ => by rw [e],h⟩

theorem Ready.repoint (r : Ready G b) (g : Minimum G)
    (m : y ∈ removable G b.H 3) (h : Watches G b.X y) :
    Step G b ⟨b.D,b.X,y⟩ y y := by
  obtain ⟨n,k⟩ := r.change g m h
  exact single n k m m rfl Iff.rfl

theorem Ready.marked (r : Ready G b) (g : Minimum G)
    (m : y ∈ removable G b.H 3) (p : Group G b.X P) (u : y ∈ P) :
    ∃ Q E Z, CoreChoices G (insert y b.D) y b.X Q E Z ∧ P = Parts.part G Q ∧
      P ∩ b.D = Q.erase y ∧
      ∀ z ∈ E, Step G b ⟨(insert y b.D).erase z,insert (Q.erase z) Z,z⟩ y z := by
  have h : Belongs G b.X y := ⟨P,p,u⟩
  obtain ⟨r',k⟩ := r.change g m (.inl h)
  obtain ⟨_,Q,E,Z,a,e,v⟩ := r.focus.stable.core g m p u
  refine ⟨Q,E,Z,a,e,v,fun z hz => ?_⟩
  let Y := insert (Q.erase z) Z
  let c : Board V := ⟨(insert y b.D).erase z,Y,z⟩
  have zj := a.inside (mem_inter.mp (a.sub hz)).1
  obtain ⟨s,no,l⟩ := a.moves _ hz
  have mem : Belongs G Y z := ⟨_,(l _).mp a.group,(Parts.mem_keys.mp (mem_inter.mp (a.sub hz)).2).1⟩
  have ok : Valid G c := member_focus mem s no
  have ueq : b.H.erase y = c.H.erase z :=
    (Board.opened m).trans (dual zj).symm
  have e' : tags G b.X (b.H.erase y) = tags G c.X c.U := by
    change _ = tags G Y (c.H.erase z)
    rw [ueq]
    ext T
    rw [mem_tags,mem_tags]
    exact ⟨fun t => t.groups l,fun t => t.groups (fun Q => (l Q).symm)⟩
  obtain ⟨w,al⟩ := r'.transfer ok l e'
  exact single w (k.trans al) m no ueq (iff_of_true h mem)
end BK9.F.Credit

end

/-! ## Dispatch -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}
structure Play (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (E : Finset V)
    : Prop where
  ready : Ready G b
  free : ¬ Belongs G b.X b.y
  opt : Ordinary G b.J b.y b.X E

theorem Ready.play (r : Ready G b) (g : Minimum G)
    (o : ¬ Belongs G b.X b.y) : ∃ E, Play G b E := by
  obtain ⟨_,_,E,m⟩ := r.focus.stable.ordinary g r.focus.rem o
  exact ⟨E,r,o,m⟩

theorem Play.arrival (p : Play G b E) (g : Minimum G) (h : z ∈ E) :
    Stable G (b.J.erase z) b.X ∧ z ∈ removable G (b.J.erase z)ᶜ 3 ∧
    ¬ Belongs G b.X z ∧ b.U = (b.J.erase z)ᶜ.erase z := by
  have m := p.ready.focus.rem
  have t : b.J.erase b.y = b.D := Board.outside (b := b) m
  obtain ⟨s,r,o,_,_⟩ := p.opt.swap (by rw [t]; exact p.ready.focus.stable) g
    (mem_insert_self ..) (by rw [t]; exact m) h
  exact ⟨s,r,o,(Board.opened (b := b) m).trans (dual (p.opt.menu.sub h)).symm⟩

theorem Play.release (p : Play G b E) (g : Minimum G)
    (h : z ∈ E) (q : Clean G b.X (b.J.erase z)ᶜ Q)
    (u : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival g h
  obtain ⟨l,k,e⟩ := p.ready.off g s r m q u
  exact ⟨l,single k e p.ready.focus.rem r m (iff_of_false p.free o)⟩

theorem Play.enter (p : Play G b E) (g : Minimum G)
    (h : z ∈ E) : ∃ x, Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival g h
  by_cases n : ∃ Q, Clean G b.X (b.J.erase z)ᶜ Q
  · obtain ⟨Q,q⟩ := n
    have a := active q.toBlock s g q.free
    obtain ⟨x,_,u⟩ := a.release3 g Subset.rfl (by rw [q.four.card_eq]; decide)
    exact ⟨x,(p.release g h q u).2⟩
  have v : Valid G ⟨b.J.erase z,b.X,z⟩ :=
    ⟨s,r,fun _ q => False.elim (n ⟨_,q⟩)⟩
  obtain ⟨k,e⟩ := p.ready.transfer v (Same.refl _ _) (congrArg (tags G b.X) m)
  exact ⟨z,single k e p.ready.focus.rem r m (iff_of_false p.free o)⟩

theorem Play.contact (p : Play G b E) (g : Minimum G)
    (h : z ∈ E) (m : Belongs G b.X x) (e : G.Adj z x) :
    x ∈ removable G (b.J.erase z)ᶜ 3 := by
  obtain ⟨s,r,o,_⟩ := p.arrival g h
  have t := s.low g r o
  have u : x ∈ (b.J.erase z)ᶜ :=
    mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover g s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

end BK9.F.Credit

end

/-! ## Waypoint -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}
inductive Walk (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) :
    ℕ → Board V → Prop
  | start (r : Ready G a) : Walk G a 0 a
  | next {n b c y z} (w : Walk G a n b) (s : Step G b c y z) : Walk G a (n+1) c

def Reaches (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) :=
  ∃ i, Walk G a i b

theorem Walk.ready (w : Walk G a i b) : Ready G b := by
  cases w with
  | start r => exact r
  | next _ s => exact s.target

theorem Walk.agree (w : Walk G a i b) : Align G a b := by
  induction w with
  | start => exact Align.refl ..
  | next _ s ih => exact ih.trans s.agree

theorem Reaches.agree (w : Reaches G a b) : Align G a b := w.choose_spec.agree
theorem Reaches.ready (w : Reaches G a b) : Ready G b := w.choose_spec.ready
theorem Reaches.step (w : Reaches G a b) (s : Step G b c y z) : Reaches G a c :=
  ⟨_,Walk.next w.choose_spec s⟩

end BK9.F.Credit

end

/-! ## TimeF -/

section
/- First entrances from Reverse.Entry with watches for the larger reachability. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Original (G : SimpleGraph V) (a : Board V) (p : V) := p ∈ a.D ∧ Belongs G a.X p

def Reference (G : SimpleGraph V) (a : Board V) (x : V) :=
  x ∈ a.H ∧ ¬ Belongs G a.X x ∧ ∃ p, Original G a p ∧ G.Adj x p

omit [DecidableRel G.Adj] in
theorem Reference.touch (u : Reference G a x) : Touch G a.X x := by
  obtain ⟨p,k,e⟩ := u.2.2
  exact ⟨p,k.2,e⟩

theorem Walk.same (w : Walk G a i b) (s : Step G b c y z) (u : Watches G a.X x) :
    x ∈ b.H.erase y ↔ x ∈ c.H.erase z :=
  s.same x (u.imp (w.agree.groups.member x).mp (w.agree.groups.touch x).mp)

theorem Walk.old (w : Walk G a i b) (s : Step G b c y z) (u : Watches G a.X x)
    (h : x ∈ b.H) (n : x ≠ y) : x ∈ c.H :=
  (mem_erase.mp ((w.same s u).mp (mem_erase.mpr ⟨n,h⟩))).2

theorem Walk.new (w : Walk G a i b) (s : Step G b c y z) (u : Watches G a.X x)
    (h : x ∈ c.H) (n : x ≠ z) : x ∈ b.H :=
  (mem_erase.mp ((w.same s u).mpr (mem_erase.mpr ⟨n,h⟩))).2

structure Entry (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (p : V) (i : ℕ) (b : Board V) (L : Finset V) : Prop where
  walk : Walk G a i b
  here : p ∈ b.H
  first : ∀ j c, Walk G a j c → p ∈ c.H → i ≤ j
  sub : L ⊆ b.H
  crit : Crit G 3 L
  start : Original G a p

def New (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (p : V) :=
  Original G a p ∧ ∃ i b, Walk G a i b ∧ p ∈ b.H

theorem earliest (g : Minimum G) (o : Original G a p) (w : Walk G a j c) (h : p ∈ c.H) :
    ∃ i b L, Entry G a p i b L ∧ i ≤ j := by
  classical
  let P : ℕ → Prop := fun i => ∃ b, Walk G a i b ∧ p ∈ b.H
  have ex : ∃ i, P i := ⟨j,c,w,h⟩
  obtain ⟨b,u,t⟩ := Nat.find_spec ex
  obtain ⟨L,l,m⟩ := exists_crit b.H (u.ready.focus.stable.split.1.not_three g)
  exact ⟨_,b,L,⟨u,t,fun i d r h => Nat.find_min' ex ⟨d,r,h⟩,l,m,o⟩,Nat.find_min' ex ⟨c,w,h⟩⟩

theorem Entry.last (e : Entry G a p i b L) :
    ∃ j c y, i = j+1 ∧ Walk G a j c ∧ Step G c b y p := by
  cases w : i with
  | zero =>
    have u := w ▸ e.walk
    cases u
    exact False.elim (mem_compl.mp e.here e.start.1)
  | succ n =>
    have u : Walk G a (n+1) b := w ▸ e.walk
    cases u with
    | @next n c _ y z v s =>
      have eq : p = z := by
        by_contra no
        have := e.first _ _ v (v.new s (.inl e.start.2) e.here no)
        omega
      subst z
      exact ⟨_,_,_,rfl,v,s⟩

theorem Entry.rem (e : Entry G a p i b L) : p ∈ removable G b.H 3 := by
  obtain ⟨_,_,_,_,_,s⟩ := e.last
  exact s.toH

theorem Entry.min_deg (e : Entry G a p i b L) : 3 ≤ degIn G L p := by
  have m := (mem_removable.mp (e.rem)).2
  apply e.crit.le_degIn
  by_contra n
  exact e.crit.1 (m.mono fun v hv => mem_erase.mpr ⟨by grind,e.sub hv⟩)

theorem Entry.earlier (e : Entry G a p i b L) (u : Watches G a.X x) (hx : x ∈ b.H)
    (ne : x ≠ p) : ∃ j c, j < i ∧ Walk G a j c ∧ x ∈ c.H := by
  obtain ⟨j,c,_,eq,w,s⟩ := e.last
  exact ⟨j,c,by omega,w,w.new s u hx ne⟩

theorem Walk.precedes (g : Minimum G)
    (w : Walk G a i b) (xo : x ∈ a.D) (hx : x ∈ b.H) (no : ¬ Belongs G a.X x)
    (pm : Belongs G a.X p) (adj : G.Adj x p) :
    ∃ j c, j ≤ i ∧ Walk G a j c ∧ p ∈ c.H := by
  induction w with
  | start => exact False.elim (mem_compl.mp hx xo)
  | @next n b c y z u s ih =>
    by_cases ne : x = z
    · subst z
      have v := u.next s
      have m := v.agree.groups
      have r := v.ready.focus.stable.contacts g s.toH
        (fun t => no ((m.member _).mpr t)) ((m.member _).mp pm) adj
      exact ⟨_,c,le_rfl,v,(mem_removable.mp r).1⟩
    obtain ⟨j,d,l,k,t⟩ := ih (u.new s (.inr ⟨_,pm,adj⟩) hx ne)
    exact ⟨j,d,by omega,k,t⟩

theorem Entry.no_original (e : Entry G a p i b L) (g : Minimum G)
    (h : Original G a p) (hx : x ∈ a.D) (n : ¬ Belongs G a.X x) (adj : G.Adj x p) :
    x ∉ b.H := by
  intro t
  obtain ⟨j,c,l,w,u⟩ := e.earlier (.inr ⟨_,h.2,adj⟩) t adj.ne
  obtain ⟨k,d,r,m,v⟩ := w.precedes g hx u n h.2 adj
  exact (e.first _ _ m v).not_gt (r.trans_lt l)

end BK9.F.Credit

end

/-! ## Awake -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Quiet (G : SimpleGraph V) (a b : Board V) (T : Finset V) :=
  T ⊆ b.H ∧ ∀ x ∈ T, ∀ v, ¬ Belongs G a.X v → G.Adj x v → (v ∈ a.H ↔ v ∈ b.H)

structure First (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) (i : ℕ) (b : Board V) : Prop where
  walk : Walk G a i b
  prior : ∀ j c, Walk G a j c → ∀ x ∈ T, x ∈ removable G c.H 3 → i ≤ j
  old : ∀ x ∈ T, Reference G a x
  hits : ∃ x ∈ T, x ∈ removable G b.H 3

theorem Walk.departed (w : Walk G a i b) (init : Reference G a x) (n : x ∉ b.H) :
    ∃ j c, Walk G a j c ∧ x ∈ removable G c.H 3 := by
  induction w with
  | start => exact (n init.1).elim
  | @next _ b c y z w s ih =>
    by_cases e : x = y
    · exact ⟨_,_,w,e ▸ s.fromH⟩
    exact ih (fun h => n (w.old s (.inr init.touch) h e))

theorem first_exists (w : Walk G a i b) (s : ∀ x ∈ T, Reference G a x)
    (xT : x ∈ T) (n : x ∉ b.H) : ∃ k d, First G a T k d := by
  classical
  let P := fun k => ∃ d, Walk G a k d ∧ ∃ v ∈ T, v ∈ removable G d.H 3
  obtain ⟨j,c,u,r⟩ := w.departed (s _ xT) n
  have ex : ∃ k, P k := ⟨j,c,u,x,xT,r⟩
  obtain ⟨d,t,h⟩ := Nat.find_spec ex
  exact ⟨_,d,t,fun j c l v p m => Nat.find_min' ex ⟨c,l,v,p,m⟩,s,h⟩

theorem Walk.follows (w : Walk G a i b) (g : Minimum G)
    (r : v ∈ removable G b.H 3) (m : ¬ Belongs G a.X v)
    (h : x ∈ b.H) (e : G.Adj x v) : x ∈ removable G b.H 3 := by
  have s := w.ready.focus.stable
  exact low_propagates (s.split.1.not_three g) r
    (s.low g r (mt (w.agree.groups.member v).mpr m)).1.le h e.symm

theorem First.advance (k : First G a T i b) (g : Minimum G)
    (u : Walk G a j c) (l : j < i) (s : Step G c d y z) (sub : T ⊆ c.H) :
    T ⊆ d.H ∧ ∀ x ∈ T, ∀ v, ¬ Belongs G a.X v → G.Adj x v →
      (v ∈ c.H → v ∈ d.H) ∧ (j+1 < i → v ∈ d.H → v ∈ c.H) := by
  have off (x) (xt : x ∈ T) : x ∈ c.H.erase y := mem_erase.mpr
    ⟨fun e => l.not_ge (k.prior _ _ u x xt (e ▸ s.fromH)),sub xt⟩
  have keep (x) (xt : x ∈ T) : x ∈ d.H.erase z :=
    (u.same s (.inr (k.old x xt).touch)).mp (off _ xt)
  refine ⟨fun _ m => (mem_erase.mp (keep _ m)).2,fun x xt v n e => ?_⟩
  have t := s.near x (off _ xt) (keep _ xt) ((u.agree.groups.touch x).mp (k.old _ xt).touch) v e
  constructor
  · intro h
    have ne : v ≠ y := fun eq => l.not_ge
      (k.prior _ _ u x xt (u.follows g (eq ▸ s.fromH) n (sub xt) e))
    exact (mem_erase.mp (t.mp (mem_erase.mpr ⟨ne,h⟩))).2
  intro l' h
  have w := u.next s
  have ne : v ≠ z := fun eq => l'.not_ge (k.prior _ _ w x xt
    (w.follows g (eq ▸ s.toH) n (mem_erase.mp (keep _ xt)).2 e))
  exact (mem_erase.mp (t.mpr (mem_erase.mpr ⟨ne,h⟩))).2

theorem First.quiet (k : First G a T i b) (g : Minimum G)
    (u : Walk G a j c) (l : j < i) : Quiet G a c T := by
  induction u with
  | start => exact ⟨fun _ h => (k.old _ h).1,fun _ _ _ _ _ => Iff.rfl⟩
  | @next n c d y z u s ih =>
    obtain ⟨sub,stay⟩ := ih (by omega)
    obtain ⟨p,q⟩ := k.advance g u (by omega) s sub
    exact ⟨p,fun x h v m e => (stay x h v m e).trans ⟨(q x h v m e).1,(q x h v m e).2 l⟩⟩

theorem First.intact (k : First G a T i b) (g : Minimum G) :
    T ⊆ b.H ∧ ∀ x ∈ T, ∀ v ∈ a.H, ¬ Belongs G a.X v → G.Adj x v → v ∈ b.H := by
  have w := k.walk
  cases w with
  | start => exact ⟨fun _ h => (k.old _ h).1,fun _ _ _ h _ _ => h⟩
  | @next n c d y z u s =>
    obtain ⟨sub,stay⟩ := k.quiet g u (by omega)
    obtain ⟨p,q⟩ := k.advance g u (by omega) s sub
    exact ⟨p,fun x h v hv m e => (q x h v m e).1 ((stay x h v m e).mp hv)⟩
end BK9.F.Credit

end

/-! ## Isolate -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

/-- The isolated choices may come from different states, as in A042. -/
def Alone (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (T : Finset V) :=
  ∀ x ∈ T, ∃ b, Reaches G a b ∧ x ∈ removable G b.H 3 ∧ T.erase x ⊆ b.D

theorem Alone.mono (u : Alone G a T) (s : S ⊆ T) : Alone G a S := by
  intro x m
  obtain ⟨b,w,r,t⟩ := u x (s m)
  exact ⟨b,w,r,(erase_subset_erase x s).trans t⟩

theorem Alone.first (u : Alone G a T) (r : ∀ x ∈ T, Reference G a x)
    (m : x ∈ T) (n : y ∈ T) (e : G.Adj x y) :
    ∃ i b, First G a T i b := by
  obtain ⟨_,w,_,t⟩ := u x m
  exact first_exists w.choose_spec r n
    (fun h => mem_compl.mp h (t (mem_erase.mpr ⟨e.ne.symm,n⟩)))

theorem Walk.group_adj (w : Walk G a i b) (g : Minimum G) (v : Reference G a x)
    (r : x ∈ removable G b.H 3) (k : Belongs G a.X p) (e : G.Adj x p) :
    p ∈ removable G b.H 3 :=
  w.ready.focus.stable.contacts g r (mt (w.agree.groups.member x).mpr v.2.1)
    ((w.agree.groups.member p).mp k) e

theorem Walk.low (w : Walk G a i b) (g : Minimum G) (v : Reference G a x)
    (r : x ∈ removable G b.H 3) : degIn G b.H x = 3 :=
  (w.ready.focus.stable.low g r (mt (w.agree.groups.member x).mpr v.2.1)).1

theorem Alone.degree (u : Alone G a T) (g : Minimum G) (h : ∀ x ∈ T, Reference G a x)
    (m : x ∈ T) : degIn G T x ≤ 2 := by
  by_contra! hi
  let S := insert x (anchors G T x)
  have sub : S ⊆ T := insert_subset m (filter_subset ..)
  have xm : x ∈ S := mem_insert_self ..
  obtain ⟨y,n,e⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by omega)
  obtain ⟨i,c,k⟩ := (u.mono sub).first (fun _ j => h _ (sub j)) xm
    (mem_insert_of_mem (mem_anchors.mpr ⟨n,e⟩)) e
  have all := (k.intact g).1
  obtain ⟨v,t,r⟩ := k.hits
  have z : x ∈ removable G c.H 3 := by
    rcases mem_insert.mp t with rfl|l
    · exact r
    exact k.walk.follows g r (h _ (sub t)).2.1 (all xm) (mem_anchors.mp l).2
  obtain ⟨p,o,f⟩ := (h _ m).2.2
  have b := (mem_removable.mp (k.walk.group_adj g (h _ m) z o.2 f)).1
  have l : insert p (anchors G T x) ⊆ anchors G c.H x := by
    intro v t
    rcases mem_insert.mp t with rfl|s
    · exact mem_anchors.mpr ⟨b,f⟩
    exact mem_anchors.mpr ⟨all (mem_insert_of_mem s),(mem_anchors.mp s).2⟩
  have j := (card_le_card l).trans (k.walk.low g (h _ m) z).le
  rw [card_insert_of_notMem (fun t => (h _ (mem_anchors.mp t).1).2.1 o.2)] at j
  unfold degIn at hi
  omega

theorem Group.five (k : Group G X P) (g : Minimum G) (s : Stable G D X)
    (r : p ∈ removable G Dᶜ 3) (h : p ∈ P) : degIn G (P ∩ D) p = 5 := by
  have t := s.marks.nodes _ (k.trace g s.marks.nodes)
  have c := (s.core g r k h).1
  have e : anchors G (P ∩ D) p = P ∩ D := by
    apply filter_true_of_mem
    exact fun i m => ((Parts.mem_keys.mp c).2 _ (mem_inter.mp m).1
      (fun eq => mem_compl.mp (mem_removable.mp r).1 (eq ▸ (mem_inter.mp m).2))).symm
  exact (congrArg Finset.card e).trans t.2.1.card_eq

theorem Alone.contact (u : Alone G a T) (g : Minimum G) (h : ∀ x ∈ T, Reference G a x)
    (m : x ∈ T) (k : Belongs G a.X p) (e : G.Adj x p) : degIn G T p ≤ 2 := by
  obtain ⟨b,w,r,t⟩ := u x m
  have j := w.choose_spec.group_adj g (h _ m) r k e
  have s := w.ready.focus.stable
  obtain ⟨P,q,v⟩ := k
  have f := ((w.agree.groups P).mp q).five g s j v
  have d : Disjoint (P ∩ b.D) (T.erase x) := disjoint_left.mpr fun _ a i =>
    (h _ (mem_erase.mp i).2).2.1 ⟨_,q,(mem_inter.mp a).1⟩
  have hi := degIn_mono (G := G) (union_subset (inter_subset_right (s₁ := P)) t) p
  rw [degIn_union d,f] at hi
  have bound := (degIn_le_degree (G := G) (b.D ∪ b.H) p).trans (g.degree_le _)
  rw [degIn_union (show Disjoint b.D b.H from disjoint_compl_right)] at bound
  have lo := s.split.1.degree g j
  have eq := degIn_insert_of_notMem (G := G) (x := p) (notMem_erase x T)
  rw [insert_erase m,ite_eq_left e.symm] at eq
  unfold Board.H at bound
  omega
end BK9.F.Credit

end

/-! ## Circuit -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Circuit (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) : Prop where
  ref : ∀ x ∈ T, Reference G a x
  alone : Alone G a T
  nonempty : T.Nonempty
  degree : ∀ x ∈ T, 2 ≤ degIn G T x
  span : ∀ S ⊆ T, S.Nonempty → (∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S) → T ⊆ S

theorem circuit_exists (u : Alone G a T) (r : ∀ x ∈ T, Reference G a x) (n : T.Nonempty)
    (d : ∀ x ∈ T, 2 ≤ degIn G T x) : ∃ S ⊆ T, Circuit G a S := by
  classical
  let F := T.powerset.filter fun S => S.Nonempty ∧ ∀ x ∈ S, 2 ≤ degIn G S x
  obtain ⟨S,k,l⟩ := exists_min_image F Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,d⟩⟩
  obtain ⟨s,h,b⟩ := mem_filter.mp k
  replace s := mem_powerset.mp s
  refine ⟨S,s,fun _ m => r _ (s m),u.mono s,h,b,?_⟩
  intro W t e c
  have g (x) (m : x ∈ W) : 2 ≤ degIn G W x := by
    refine (b _ (t m)).trans (card_le_card ?_)
    intro y j
    obtain ⟨p,q⟩ := mem_anchors.mp j
    exact mem_anchors.mpr ⟨c _ m _ p q,q⟩
  exact (eq_of_subset_of_card_le t (l W (mem_filter.mpr ⟨mem_powerset.mpr (t.trans s),e,g⟩))).symm.subset

namespace Circuit
theorem first (t : Circuit G a T) : ∃ i b, First G a T i b := by
  obtain ⟨x,m⟩ := t.nonempty
  obtain ⟨y,n,e⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by have := t.degree _ m;omega)
  exact t.alone.first t.ref m n e

theorem twice (t : Circuit G a T) (g : Minimum G) (m : x ∈ T) :
    degIn G T x = 2 := le_antisymm (t.alone.degree g t.ref m) (t.degree _ m)

theorem spread (t : Circuit G a T) (g : Minimum G) (w : Walk G a i b) (s : T ⊆ b.H)
    (j : x ∈ T) (r : x ∈ removable G b.H 3) : T ⊆ removable G b.H 3 := by
  have k : T ⊆ T ∩ removable G b.H 3 := by
    apply t.span _ inter_subset_left ⟨x,mem_inter.mpr ⟨j,r⟩⟩
    intro v vm u um e
    obtain ⟨p,q⟩ := mem_inter.mp vm
    exact mem_inter.mpr ⟨um,w.follows g q (t.ref _ p).2.1 (s um) e.symm⟩
  exact k.trans inter_subset_right

theorem all (t : Circuit G a T) (g : Minimum G) (k : First G a T i b) :
    T ⊆ removable G b.H 3 := by
  obtain ⟨x,h,r⟩ := k.hits
  exact t.spread g k.walk (k.intact g).1 h r

theorem anchor_set (t : Circuit G a T) (g : Minimum G) (k : First G a T i b)
    (m : x ∈ T) (o : Original G a p) (e : G.Adj x p) :
    anchors G b.H x = insert p (anchors G T x) := by
  have r := t.all g k m
  have f := k.walk.group_adj g (t.ref _ m) r o.2 e
  have s : insert p (anchors G T x) ⊆ anchors G b.H x := insert_subset (mem_anchors.mpr ⟨(mem_removable.mp f).1,e⟩)
    (filter_subset_filter (G.Adj x) (k.intact g).1)
  symm
  apply eq_of_subset_of_card_le s
  have n : p ∉ anchors G T x := fun h => (t.ref _ (mem_anchors.mp h).1).2.1 o.2
  rw [card_insert_of_notMem n]
  exact (k.walk.low g (t.ref _ m) r).le.trans (Nat.succ_le_succ (t.degree _ m))

theorem only (t : Circuit G a T) (g : Minimum G) (m : x ∈ T)
    (o : Original G a p) (e : G.Adj x p) (h : Belongs G a.X q) (f : G.Adj x q) : q = p := by
  obtain ⟨i,b,k⟩ := t.first
  have d := k.walk.group_adj g (t.ref _ m) (t.all g k m) h f
  have v := mem_anchors.mpr ⟨(mem_removable.mp d).1,f⟩
  rw [t.anchor_set g k m o e] at v
  exact (mem_insert.mp v).resolve_right fun j => (t.ref _ (mem_anchors.mp j).1).2.1 h

theorem isolated (t : Circuit G a T) (g : Minimum G) (m : x ∈ T) (h : y ∈ a.H)
    (f : G.Adj x y) : y ∈ T := by
  obtain ⟨i,b,k⟩ := t.first
  obtain ⟨p,o,e⟩ := (t.ref _ m).2.2
  have n : y ≠ p := fun eq => mem_compl.mp h (eq ▸ o.1)
  have off : ¬ Belongs G a.X y := fun j => n (t.only g m o e j f)
  have v := mem_anchors.mpr ⟨(k.intact g).2 x m y h off f,f⟩
  rw [t.anchor_set g k m o e] at v
  exact (mem_anchors.mp ((mem_insert.mp v).resolve_left n)).1
end Circuit
end BK9.F.Credit

end

/-! ## Waiver -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

/-- Exempt all minimum-time labels on a circuit. The subsequent estimates
apply simultaneously even when several labels attain that time. -/
structure Waiver (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) (x p : V) : Prop where
  circ : Circuit G a T
  point : x ∈ T
  pos : Original G a p
  link : G.Adj x p
  least : ∀ i b L, Entry G a p i b L → ∀ y ∈ T, ∀ q, Original G a q → G.Adj y q →
    ∀ j c, Walk G a j c → q ∈ c.H → i ≤ j

def Exempt (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  ∃ T p, Waiver G a T x p

def Charged (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  Reference G a x ∧ ¬ Exempt G a x

theorem Circuit.exempt (t : Circuit G a T) (g : Minimum G) : ∃ x ∈ T, Exempt G a x := by
  classical
  let P := fun j => ∃ y ∈ T, ∃ q, Original G a q ∧ G.Adj y q ∧ ∃ c, Walk G a j c ∧ q ∈ c.H
  obtain ⟨i,b,k⟩ := t.first
  obtain ⟨x,u,r⟩ := k.hits
  obtain ⟨p,o,e⟩ := (t.ref _ u).2.2
  have h := (mem_removable.mp (k.walk.group_adj g (t.ref _ u) r o.2 e)).1
  have ex : ∃ j, P j := ⟨i,x,u,p,o,e,b,k.walk,h⟩
  obtain ⟨v,m,q,n,f,c,w,s⟩ := Nat.find_spec ex
  exact ⟨v,m,T,q,t,m,n,f,fun _ _ _ l y z p o e _ _ u k =>
    (l.first _ _ w s).trans (Nat.find_min' ex ⟨y,z,p,o,e,_,u,k⟩)⟩

theorem Waiver.another (w : Waiver G a T x p) (g : Minimum G) :
    ∃ y ∈ T, ∃ q, Original G a q ∧ G.Adj y q ∧ q ≠ p := by
  have l := w.circ.alone.contact g w.circ.ref w.point w.pos.2 w.link
  have link : anchors G T x ⊆ T.erase x := fun _ h => mem_erase_of_mem_anchors h
  have := (w.circ.degree x w.point).trans (card_le_card link)
  have := card_erase_add_one w.point
  obtain ⟨y,m,t⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G T p).card < T.card from l.trans_lt (by omega))
  obtain ⟨q,o,e⟩ := (w.circ.ref _ m).2.2
  exact ⟨y,m,q,o,e,fun eq => t (mem_anchors.mpr ⟨m,eq ▸ e.symm⟩)⟩

theorem Waiver.absent (w : Waiver G a T x p) (e : Entry G a p j d L)
    (t : Walk G a j c) (m : p ∈ c.H) (k : y ∈ T) (o : Original G a q)
    (u : G.Adj y q) (ne : q ≠ p) : q ∉ c.H := by
  intro h
  cases j with
  | zero =>
    cases t
    exact (mem_compl.mp m w.pos.1).elim
  | succ j =>
    cases t with
    | @next _ v _ _ z r s =>
      have eq : p = z := by
        by_contra no
        have := e.first _ _ r (r.new s (.inl w.pos.2) m no)
        omega
      have prev := r.new s (.inl o.2) h (eq ▸ ne)
      have := w.least _ _ _ e y k q o u _ _ r prev
      omega

theorem Waiver.before (w : Waiver G a T x p) (g : Minimum G) (e : Entry G a p j d L)
    (k : First G a T i b) : j < i := by
  have h := (mem_removable.mp
    (k.walk.group_adj g (w.circ.ref _ w.point) (w.circ.all g k w.point) w.pos.2 w.link)).1
  refine (e.first _ _ k.walk h).lt_of_ne ?_
  rintro rfl
  obtain ⟨y,m,q,o,u,n⟩ := w.another g
  exact w.absent e k.walk h m o u n
    (mem_removable.mp (k.walk.group_adj g (w.circ.ref _ m) (w.circ.all g k m) o.2 u)).1

theorem Waiver.quiet (w : Waiver G a T x p) (g : Minimum G) (e : Entry G a p j d L) :
    Quiet G a d T := by
  obtain ⟨_,_,k⟩ := w.circ.first
  exact k.quiet g e.walk (w.before g e k)
end BK9.F.Credit

end

/-! ## Still -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

theorem Waiver.cover (w : Waiver G a T x p) (g : Minimum G) (e : Entry G a p j d L)
    (m : y ∈ T) (o : Original G a q) (u : G.Adj y q) :
    anchors G d.H y ⊆ insert q (anchors G T y) := by
  intro z t
  obtain ⟨f,l⟩ := mem_anchors.mp t
  by_cases k : Belongs G a.X z
  · exact mem_insert.mpr (.inl (w.circ.only g m o u k l))
  have h := ((w.quiet g e).2 _ m z k l).mpr f
  exact mem_insert_of_mem (mem_anchors.mpr ⟨w.circ.isolated g m h l,l⟩)

theorem Waiver.disjoint (w : Waiver G a T x p) (g : Minimum G) (e : Entry G a p j d L) :
    Disjoint T L := by
  have keep (v) (m : v ∈ T) (n : v ∈ L) (q) (o : Original G a q) (u : G.Adj v q) :
      insert q (anchors G T v) ⊆ L := by
    have sub : anchors G L v ⊆ insert q (anchors G T v) :=
      (filter_subset_filter (G.Adj v) e.sub).trans (w.cover g e m o u)
    have eq := eq_of_subset_of_card_le sub
      ((card_insert_le ..).trans ((Nat.succ_le_succ (w.circ.twice g m).le).trans (e.crit.le_degIn n)))
    rw [← eq]
    exact filter_subset ..
  by_contra bad
  obtain ⟨y,m,n⟩ := not_disjoint_iff.mp bad
  have all : T ⊆ T ∩ L := by
    apply w.circ.span _ inter_subset_left ⟨y,mem_inter.mpr ⟨m,n⟩⟩
    intro v k z zm f
    obtain ⟨t,r⟩ := mem_inter.mp k
    obtain ⟨q,o,u⟩ := (w.circ.ref _ t).2.2
    exact mem_inter.mpr ⟨zm,keep _ t r q o u (mem_insert_of_mem (mem_anchors.mpr ⟨zm,f⟩))⟩
  obtain ⟨z,h,q,o,u,l⟩ := w.another g
  exact w.absent e e.walk e.here h o u l (e.sub
    (keep _ h (mem_inter.mp (all h)).2 q o u (mem_insert_self ..)))

theorem Exempt.witness (h : Exempt G a x) (g : Minimum G) (u : Belongs G a.X p)
    (l : G.Adj p x) : ∃ T, Waiver G a T x p := by
  obtain ⟨T,q,w⟩ := h
  have eq := w.circ.only g w.point w.pos w.link u l.symm
  exact ⟨T,eq ▸ w⟩

theorem Alone.paths (u : Alone G a T) (g : Minimum G) (r : ∀ x ∈ T, Charged G a x) :
    Paths G T := by
  refine ⟨fun _ m => u.degree g (fun _ h => (r _ h).1) m,?_⟩
  intro S s n
  by_contra! no
  obtain ⟨_,k,t⟩ := circuit_exists (u.mono s) (fun _ h => (r _ (s h)).1) n no
  obtain ⟨_,m,h⟩ := t.exempt g
  exact (r _ (s (k m))).2 h

omit [Fintype V] in
theorem Menu.no_paths (h : Menu G J y E) (p : Paths G E) : False := by
  rcases h with ⟨Z,_,_,k,rfl⟩|⟨Q,_,q,s,_,l⟩
  · have no (T v) (u : Attached G (keep J Z) T v) : False :=
      p.no_clique u.1 u.2.1.card_eq.ge (fun _ m _ n => u.2.1.isClique m n)
    exact k.stop ⟨p.1,fun S s n j => by
      obtain ⟨x,m,h⟩ := p.2 S s n
      have := j x m
      omega⟩ (fun _ _ _ u => (no _ _ u).elim) (fun _ _ _ _ u => (no _ _ u).elim)
  exact p.no_clique (Subset.refl _) (by omega) (fun _ v _ w => q.isClique (s v) (s w))
end BK9.F.Credit

end
