import TriPeel

/-! If every attempted inequality makes a K5, the three remaining
contacts have an entire component to themselves after deletion. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

def Rest (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (x : V) :=
  G.neighborFinset x \ Q

theorem restBound (T : Triple G Q) (c : Cap G) (t : Touch G Q x) :
    #(Rest G Q x) ≤ 3 := by
  have le := T.low c t
  obtain ⟨_,q,m,e⟩ := t
  have pos : 0 < #(G.neighborFinset x ∩ Q) :=
    card_pos.mpr ⟨q,mem_inter.mpr ⟨(mem_neighborFinset ..).mpr e.symm,m⟩⟩
  have h := card_sdiff_add_card_inter (G.neighborFinset x) Q
  rw [card_neighborFinset_eq_degree] at h
  unfold Rest
  omega

theorem commonBound (T : Triple G Q) (c : Cap G) (m : Common G Q x) :
    #(Rest G Q x) ≤ 1 := by
  have le := T.low c (m.touch T.ne)
  have sub : Q ⊆ G.neighborFinset x := fun v h => (mem_neighborFinset ..).mpr (m.2 v h).symm
  rw [Rest,card_sdiff_of_subset sub,card_neighborFinset_eq_degree,T.size]
  omega

theorem saturated (T : Triple G Q) (c : Cap G) (t : Touch G Q x)
    (sz : #(Rest G Q x) = 3) : #(G.neighborFinset x ∩ Q) ≤ 1 := by
  have le := T.low c t
  have h := card_sdiff_add_card_inter (G.neighborFinset x) Q
  rw [card_neighborFinset_eq_degree] at h
  unfold Rest at sz
  omega

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem plain (no : G.CliqueFree 5) (Q : Finset V) (x : V) : (peel G Q x x).CliqueFree 5 := by
  rintro U ⟨h,m⟩
  exact no U ⟨fun a ma b mb d => (h ma mb d).2.2.resolve_right (fun l => l.1 rfl),m⟩

theorem forced (T : Triple G Q) (c : Cap G) (no : G.CliqueFree 5)
    (tx : Touch G Q x) (ty : Touch G Q y) (d : x ≠ y)
    (bad : ¬ (peel G Q x y).CliqueFree 5) :
    #(Rest G Q x) = 3 ∧ Rest G Q x = Rest G Q y ∧ G.IsClique ↑(Rest G Q x) := by
  unfold CliqueFree at bad
  push Not at bad
  obtain ⟨U,k,m⟩ := bad
  have both : x ∈ U ∧ y ∈ U := by
    by_contra a
    apply no U
    refine ⟨fun u mu v mv ne => ?_,m⟩
    rcases (k mu mv ne).2.2 with h|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact h
    · exact (a ⟨mu,mv⟩).elim
    exact (a ⟨mv,mu⟩).elim
  let S := U \ {x,y}
  have size : #S = 3 := by
    have h : ({x,y} : Finset V) ⊆ U := insert_subset both.1 (singleton_subset_iff.mpr both.2)
    rw [show S = U \ {x,y} from rfl,card_sdiff_of_subset h,card_pair d,m]
  have off (v) (h : v ∈ S) (a) (ma : a ∈ U) (ne : v ≠ a) : v ∈ Rest G Q a := by
    obtain ⟨mv,t⟩ := mem_sdiff.mp h
    have e := k ma mv ne.symm
    simp only [mem_insert,mem_singleton,not_or] at t
    exact mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr (e.2.2.resolve_right
      (fun l => l.2.elim (fun j => t.2 j.2) (fun j => t.1 j.2))),e.2.1⟩
  have eq (a) (ma : a ∈ U) (h : a ∈ ({x,y} : Finset V)) (hit : Touch G Q a) :
      S = Rest G Q a := by
    apply eq_of_subset_of_card_le _ ((restBound T c hit).trans size.ge)
    exact fun v m => off v m _ ma (fun e => (mem_sdiff.mp m).2 (e.symm ▸ h))
  have ex := eq x both.1 (by simp) tx
  have ey := eq y both.2 (by simp) ty
  rw [← ex,← ey]
  exact ⟨size,rfl,fun a ma b mb ne => (mem_neighborFinset ..).mp
    (mem_sdiff.mp (off b mb _ (mem_sdiff.mp ma).1 ne.symm)).1⟩

def Outside (G : SimpleGraph V) (Q : Finset V) (f : V → C) :=
  ∀ a ∉ Q, ∀ b ∉ Q, G.Adj a b → f a ≠ f b

theorem recolor (c : Cap G) (P S : Finset V) (f : V → C) (o : Outside G Q f)
    (sz : #S = 3) (cl : G.IsClique ↑S) (big : 3 ≤ #P)
    (eq : ∀ a ∈ P, Rest G Q a = S) (outside : ∀ a ∈ P, a ∉ Q)
    (D : Finset V) (small : #D ≤ 2) (ds : Disjoint P D)
    (all : ∀ a ∈ P, ∀ b ∈ P, f a = f b) :
    ∃ g, Outside G Q g ∧ ∃ d, (∀ a ∈ P, g a = d) ∧ ∀ v ∈ D, g v ≠ d := by
  have pair (a) (ma : a ∈ P) (b) (mb : b ∈ S) : G.Adj a b :=
    (mem_neighborFinset ..).mp (mem_sdiff.mp (show b ∈ Rest G Q a by rw [eq _ ma]; exact mb)).1
  have dis : Disjoint P S := disjoint_left.mpr fun a m n => (pair a m a n).ne rfl
  have closed (a) (ma : a ∈ P ∪ S) (b) (out : b ∉ Q) (e : G.Adj a b) : b ∈ P ∪ S := by
    rcases mem_union.mp ma with h|h
    · apply mem_union_right
      rw [← eq _ h]
      exact mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,out⟩
    have sub : P ∪ S.erase a ⊆ G.neighborFinset a := by
      intro v m
      rw [mem_neighborFinset]
      rcases mem_union.mp m with k|k
      · exact (pair _ k _ h).symm
      exact cl h (mem_erase.mp k).2 (mem_erase.mp k).1.symm
    have le : #(G.neighborFinset a) ≤ #(P ∪ S.erase a) := by
      rw [card_neighborFinset_eq_degree,card_union_of_disjoint
        (disjoint_of_subset_right (erase_subset ..) dis),card_erase_of_mem h,sz]
      have := c a; omega
    have m : b ∈ P ∪ S.erase a := (eq_of_subset_of_card_le sub le).symm ▸ (mem_neighborFinset ..).mpr e
    exact union_subset_union Subset.rfl (erase_subset ..) m
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < #P by omega)
  obtain ⟨d,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show #(D.image f) < #(univ : Finset C) by
      rw [card_univ,Fintype.card_fin]; have := card_image_le (s := D) (f := f); omega)
  let σ := Equiv.swap (f a) d
  let g (x) := if x ∈ P ∪ S then σ (f x) else f x
  refine ⟨g,?_,d,fun x m => ?_,fun x m => ?_⟩
  · intro x ox y oy j
    have e : x ∈ P ∪ S ↔ y ∈ P ∪ S := ⟨fun h => closed _ h _ oy j,fun h => closed _ h _ ox j.symm⟩
    have l := o x ox y oy j
    unfold g
    simp only [e]; split <;> first | exact σ.injective.ne l | exact l
  · simp [g,m,all x m a ma,σ]
  unfold g
  split
  · next h =>
    have hx := (mem_union.mp h).resolve_left (fun v => disjoint_left.mp ds v m)
    have out : x ∉ Q := (mem_sdiff.mp (show x ∈ Rest G Q a by rw [eq a ma]; exact hx)).2
    have neq := o _ (outside _ ma) _ out (pair a ma x hx)
    exact σ.injective.ne neq.symm |>.trans_eq (show σ (f a) = d by simp [σ])
  exact fun e => miss (mem_image.mpr ⟨x,m,e⟩)

end Reopen.Door.Clear.Tri
