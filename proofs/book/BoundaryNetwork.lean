import BoundaryReach

/-! # Every nonempty family of two-way links has a component of degree at most two -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ}  {P R : Finset V} {z r : V}


local notation "Hh" => hi G S
local notation "Ll" => lo G S

structure Link (G : SimpleGraph V) [DecidableRel G.Adj] (S D P : Finset V) (x : V) : Prop where
  left : Component G (lo G S) D
  right : Component G (lo G S) P
  ne : D ≠ P
  port : x ∈ ports G (hi G S) D
  other : x ∈ ports G (hi G S) P
  cover : ∀ v ∈ lo G S, G.Adj x v → v ∈ D ∨ v ∈ P
  first : Responsive G D x
  second : Responsive G P x

theorem Link.rev (e : Link G S D P x) : Link G S P D x :=
  ⟨e.right,e.left,e.ne.symm,e.other,e.port,fun _ i h => (e.cover _ i h).symm,e.second,e.first⟩

theorem Link.step (e : Link G S L P x) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (t : Trace G S D y L) (start : x = y ∨ (Component G Ll D ∧ D ≠ L ∧ D ≠ P)) :
    Trace G S D y P := by
  have h := (mem_filter.mp e.port).1
  refine .step t e.right h ?_ ?_ e.second
  · rcases start with k|⟨d,i,j⟩
    · exact .inl k
    right
    rintro ⟨v,m,a⟩
    rcases e.cover v (d.sub m) a.symm with n|n
    · exact i (d.unique e.left m n)
    exact j (d.unique e.right m n)
  apply le_trans _ (two x h)
  apply card_le_card
  intro v m
  obtain ⟨i,a⟩ := mem_anchors.mp m
  obtain ⟨b,l⟩ := mem_sdiff.mp i
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨b,fun u => l (mem_union.mpr (e.cover v u a))⟩,a⟩

variable {A B : Finset (Finset V)}

def Joined (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (B : Finset (Finset V)) :=
  ∀ D, Component G (lo G S) D → D ∉ B → ∀ y, ∀ L ∈ B, Trace G S D y L →
    ∀ P ∈ B, Trace G S D y P

theorem Joined.insert_link (b : Joined G S B) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (m : L ∈ B) (e : Link G S L P x) : Joined G S (insert P B) := by
  intro U u out y Q a t W h
  obtain ⟨p,no⟩ := not_or.mp (mt mem_insert.mpr out)
  have n : U ≠ L := fun i => no (i.symm ▸ m)
  have s : Trace G S U y L := by
    rcases mem_insert.mp a with rfl|k
    · exact e.rev.step two t (.inr ⟨u,p,n⟩)
    exact b _ u no _ _ k t _ m
  rcases mem_insert.mp h with rfl|k
  · exact e.step two s (.inr ⟨u,n,p⟩)
  exact b _ u no _ _ m s _ k

noncomputable def endsIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) (D : Finset V) :=
  (hi G S).filter fun x => ∃ P ∈ A, Link G S D P x

/-- Grow a connected set with an edge leaving it until it cannot grow.
Every neighbour of the outside endpoint is now inside. -/
theorem far_end (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (inside : L ∈ A) (out : P ∈ A) (e : Link G S L P x) :
    ∃ U ∈ A, U ≠ L ∧ Component G Ll U ∧
      ∀ v ∈ endsIn G S A U, ∀ w ∈ endsIn G S A U, Back G S U v w := by
  let openSet (B : Finset (Finset V)) := L ∈ B ∧ Joined G S B ∧
    ∃ Q ∈ B, ∃ U ∈ A, U ∉ B ∧ ∃ z, Link G S Q U z
  have seed : openSet {L} := by
    refine ⟨mem_singleton_self _,fun _ _ _ _ Q a t W h => ?_,L,mem_singleton_self _,P,out,
      fun i => e.ne (mem_singleton.mp i).symm,x,e⟩
    rw [mem_singleton.mp a] at t
    rwa [mem_singleton.mp h]
  obtain ⟨B,k,m⟩ := exists_max_image (A.powerset.filter openSet) card
    ⟨{L},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr inside),seed⟩⟩
  obtain ⟨sub,li,j,Q,a,U,u,n,z,f⟩ := mem_filter.mp k
  have back (W) (w : W ∈ A) (v) (g : Link G S U W v) : W ∈ B := by
    by_contra no
    have t : openSet (insert U B) :=
      ⟨mem_insert_of_mem li,j.insert_link two a f,U,mem_insert_self ..,W,w,fun l =>
        no ((mem_insert.mp l).elim (fun i => (g.ne i.symm).elim) id),v,g⟩
    have le := m (insert U B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset u (mem_powerset.mp sub)),t⟩)
    rw [card_insert_of_notMem n] at le
    omega
  refine ⟨U,u,fun eq => n (eq.symm ▸ li),f.right,fun v i w l r h hit => ?_⟩
  obtain ⟨V',q,vy⟩ := (mem_filter.mp i).2
  obtain ⟨W,p,wy⟩ := (mem_filter.mp l).2
  rcases vy.cover _ h hit with y|y
  · exact ⟨U,.start,y⟩
  exact ⟨V',j U f.right n w W (back _ p _ wy) (wy.step two .start (.inl rfl))
    V' (back _ q _ vy),y⟩

theorem end_component (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (inside : L ∈ A) (out : P ∈ A) (e : Link G S L P x) :
    ∃ U ∈ A, Component G Ll U ∧
      ∀ v ∈ endsIn G S A U, ∀ w ∈ endsIn G S A U, Back G S U v w := by
  obtain ⟨U,u,_,d,t⟩ := far_end two inside out e
  exact ⟨U,u,d,t⟩

theorem few_internal (crit : CriticalOn G S) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    {U : Finset V} (d : Component G Ll U)
    (h : ∀ v ∈ endsIn G S A U, ∀ w ∈ endsIn G S A U, Back G S U v w) :
    (endsIn G S A U).card ≤ 2 ∧
      ∀ v ∈ endsIn G S A U, ∀ w ∈ endsIn G S A U, ¬G.Adj v w := by
  have b : Base G S U := ⟨crit,d.sub,d.nonempty,two⟩
  let X := endsIn G S A U
  have info (v) (i : v ∈ X) : v ∈ Hh ∧ v ∈ ports G Hh U ∧ Responsive G U v := by
    obtain ⟨l,_,_,a⟩ := mem_filter.mp i
    exact ⟨l,a.port,a.first⟩
  have via (v) (i : v ∈ X) (w) (j : w ∈ X) (n : v ≠ w) :=
    (h _ i _ j).via d (info _ i).2.1 n
  refine ⟨?_,fun v i w j a =>
    (b.transfer (info _ i).1 (info _ j).1 (via _ i _ j a.ne) (info _ i).2.2).2 a⟩
  rcases X.eq_empty_or_nonempty with t|⟨v,i⟩
  · change X.card ≤ 2; simp [t]
  have q : (X.erase v).card ≤ 1 := by
    apply card_le_one.mpr
    intro y k z l
    obtain ⟨uy,r⟩ := mem_erase.mp k
    obtain ⟨uz,s⟩ := mem_erase.mp l
    by_contra yz
    exact b.no_fork (info _ i).1 (info _ r).1 (info _ s).1 uy.symm uz.symm yz
      (via _ i _ r uy.symm) (via _ i _ s uz.symm) (via _ r _ s yz) (info _ i).2.2
  rw [card_erase_of_mem i] at q
  change X.card ≤ 2
  omega

theorem sparse_network (crit : CriticalOn G S) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (inside : L ∈ A) (out : P ∈ A) (e : Link G S L P x) :
    ∃ U ∈ A, Component G Ll U ∧ (endsIn G S A U).card ≤ 2 ∧
      ∀ v ∈ endsIn G S A U, ∀ w ∈ endsIn G S A U, ¬G.Adj v w := by
  obtain ⟨U,m,d,h⟩ := end_component two inside out e
  exact ⟨U,m,d,few_internal crit two d h⟩

end ThreeEdges.Boundary
