import Reverse.Ordinary

/-! A single exchange statement covering every local configuration.
The two sorts of ordinary menus are exactly those needed in B-006 §9. -/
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
