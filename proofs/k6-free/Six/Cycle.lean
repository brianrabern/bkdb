import Six.Near

/-! # All positions on the odd cycle of a high are interchangeable -/
open Finset Relation
open BK9.K6Free (e2_erase e2_insert degIn_insert_self degIn_erase_self
  degIn_insert_of_notMem colOn_union_add)
namespace BK9.Six
open GallaiForest
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C D P A : Finset V} {x y p : V}

variable (d : ∀ v, G.degree v ≤ 6)
include d

theorem blocked (o : Opt G J R) (hx : High G J x) : ¬ ColOn G (insert x R) 2 := by
  intro c
  have n := disjoint_left.mp o.1.1 hx.1
  have s : Split G (J.erase x) (insert x R) := by
    refine ⟨disjoint_left.mpr ?_,?_,c⟩
    · intro i hi j
      exact disjoint_left.mp o.1.1 (mem_erase.mp hi).2
        ((mem_insert.mp j).resolve_left (mem_erase.mp hi).1)
    rw [← o.1.2.1]
    have := hx.1
    ext
    simp only [mem_union,mem_erase,mem_insert]
    grind
  have l := o.2 _ _ s
  have k := two d o hx
  have u := e2_erase (G := G) hx.1
  have v := e2_insert (G := G) n
  have b := card_pos.mpr (show J.Nonempty from ⟨x,hx.1⟩)
  have a := hx.2
  unfold cost at l
  rw [card_erase_of_mem hx.1] at l
  omega

structure Position (G : SimpleGraph V) [DecidableRel G.Adj] (A P : Finset V) (p : V) : Prop where
  mem : p ∈ P
  out : p ∉ A
  opt : Opt G (insert p A) (P.erase p)
  high : High G (insert p A) p

omit d in
theorem start (o : Opt G J R) (hx : High G J x) :
    Position G (J.erase x) (insert x R) x := by
  refine ⟨mem_insert_self _ _,notMem_erase _ _,?_,?_⟩
  · rw [insert_erase hx.1,erase_insert (disjoint_left.mp o.1.1 hx.1)]
    exact o
  rwa [insert_erase hx.1]

theorem shift (a : Position G A P x) (hy : y ∈ P) (e : G.Adj x y) :
    Position G A P y := by
  have m := mem_erase.mpr ⟨e.ne.symm,hy⟩
  have k := exchange_data d a.opt a.high m e
  have eq : insert x ((P.erase x).erase y) = P.erase y := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨e.ne,a.mem⟩)]
  rw [erase_insert a.out,eq] at k
  exact ⟨hy,fun i => disjoint_left.mp a.opt.1.1 (mem_insert_of_mem i) m,k.1,k.2.2⟩

theorem travel (a : Position G A P x) (path : Reach G P x p) : Position G A P p := by
  induction path with
  | refl => exact a
  | tail _ e ih => exact shift d ih e.2 e.1

theorem full (a : Position G A P x) : G.degree x = 6 := by
  have h := two d a.opt a.high
  have i := degIn_le_degree (G := G) (insert x A ∪ P.erase x) x
  rw [degIn_union a.opt.1.1,h,a.high.2] at i
  exact le_antisymm (d x) i

structure Ring (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V) (x : V)
    (C : Finset V) : Prop where
  root : x ∈ C
  crit : Crit G 2 C
  sub : C ⊆ insert x R
  odd : OddCycleOn G C
  large : 5 ≤ C.card
  closed : ∀ a ∈ C, ∀ b ∈ insert x R, G.Adj a b → b ∈ C
  move : ∀ p ∈ C, Position G (J.erase x) (insert x R) p
  sat : ∀ p ∈ C, G.degree p = 6

theorem ring (free : G.CliqueFree 3) (o : Opt G J R) (hx : High G J x) :
    ∃ C, Ring G J R x C := by
  obtain ⟨T,sub,cr⟩ := exists_crit _ (blocked d o hx)
  have i : x ∈ T := by
    by_contra n
    exact cr.1 (o.1.2.2.mono fun z hz => (mem_insert.mp (sub hz)).resolve_left
      (fun e => n (e ▸ hz)))
  have moves : ∀ p ∈ T, Position G (J.erase x) (insert x R) p :=
    fun p hp => travel d (start o hx) (Reach.mono (cr.connOn x i p hp) sub)
  have eq : ∀ p ∈ T, anchors G T p = anchors G (insert x R) p := by
    intro p hp
    have a := moves p hp
    have k := two d a.opt a.high
    rw [degIn_erase_self] at k
    exact eq_of_subset_of_card_le (filter_subset_filter _ sub) (k.le.trans (cr.le_degIn hp))
  have reg : ∀ p ∈ T, degIn G T p = 2 := by
    intro p hp
    have a := moves p hp
    have k := two d a.opt a.high
    rw [degIn_erase_self] at k
    rw [degIn,eq p hp]
    exact k
  have nc : ¬ CliqueOn G T := by
    intro cl
    obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp
      (show 1 < (anchors G T x).card from (show 1 < degIn G T x by rw [reg x i]; decide))
    obtain ⟨m,e⟩ := mem_anchors.mp ha
    obtain ⟨j,f⟩ := mem_anchors.mp hb
    exact no_common free e f.symm (cl _ j _ m n.symm)
  have odd : OddCycleOn G T := by
    by_contra no
    obtain ⟨c,k,l⟩ := brooks_set cr.connOn (S := range 2)
      (fun p hp => by rw [card_range,reg p hp]) nc no
    exact cr.1 ⟨c,fun _ h => mem_range.mp (k _ h),l⟩
  have big : 5 ≤ T.card := by
    have ne : T.card ≠ 3 := by
      intro size
      apply nc
      intro a ha b hb ab
      have l : anchors G T a = T.erase a := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · obtain ⟨j,e⟩ := mem_anchors.mp hz
          exact mem_erase.mpr ⟨e.ne.symm,j⟩
        rw [card_erase_of_mem ha,size]
        exact (reg a ha).ge
      exact (mem_anchors.mp (l.symm ▸ mem_erase.mpr ⟨ab.symm,hb⟩ :
        b ∈ anchors G T a)).2
    obtain ⟨k,r⟩ := odd.1
    have := odd.2.1
    omega
  refine ⟨T,i,cr,sub,odd,big,?_,moves,fun _ h => full d (moves _ h)⟩
  intro p hp b hb e
  have j : b ∈ anchors G T p := by rw [eq p hp]; exact mem_anchors.mpr ⟨hb,e⟩
  exact (mem_anchors.mp j).1

/-- A second, nonadjacent high cannot see any of the alternate positions. -/
theorem avoid (_o : Opt G J R) (hx : High G J x) (hy : High G J y)
    (n : x ≠ y) (miss : ¬ G.Adj x y) (a : Ring G J R x C) (hp : p ∈ C) :
    ¬ G.Adj p y := by
  intro b
  have j := mem_erase.mpr ⟨n.symm,hy.1⟩
  have k := a.move p hp
  have l := max_four d k.opt (mem_insert_of_mem j)
  rw [degIn_insert_of_notMem k.out] at l
  have t := degIn_insert_of_notMem (G := G) (x := y) (notMem_erase x J)
  rw [insert_erase hx.1,hy.2] at t
  have v : ¬ G.Adj y x := fun e => miss e.symm
  simp only [b.symm,v,↓reduceIte] at l t
  omega

theorem apart (o : Opt G J R) (hx : High G J x) (hy : High G J y)
    (n : x ≠ y) (miss : ¬ G.Adj x y) (a : Ring G J R x C) (b : Ring G J R y D) :
    Disjoint C D ∧ ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v := by
  have out : y ∉ C := fun h => disjoint_left.mp o.1.1 hy.1
    ((mem_insert.mp (a.sub h)).resolve_left n.symm)
  have dis : Disjoint C D := by
    refine disjoint_left.mpr fun u hu hd => ?_
    have r : Reach G D u y := b.odd.2.2.1 u hd y b.root
    apply out
    clear hd
    generalize eq : y = t at r ⊢
    clear eq
    induction r with
    | refl => exact hu
    | @tail i j _ e ih =>
      rcases mem_insert.mp (b.sub e.2) with m|k
      · exact (avoid d o hx hy n miss a ih (m ▸ e.1)).elim
      exact a.closed i ih j (mem_insert_of_mem k) e.1
  refine ⟨dis,fun i hi j hj e => ?_⟩
  rcases mem_insert.mp (b.sub hj) with rfl|k
  · exact avoid d o hx hy n miss a hi e
  exact disjoint_left.mp dis (a.closed i hi j (mem_insert_of_mem k) e) hj

end BK9.Six
