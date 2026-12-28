import LowGraph

/-! Removing a high triangle with two common low neighbors.
We leave isolated vertices in the ground set. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

structure Triple (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop where
  size : #Q = 3
  high : ∀ x ∈ Q, G.degree x = 5
  clique : G.IsClique ↑Q
  closed : ∀ x ∈ Q, ∀ y, G.degree y = 5 → G.Adj x y → y ∈ Q

def Common (G : SimpleGraph V) (Q : Finset V) (u : V) :=
  u ∉ Q ∧ ∀ x ∈ Q, G.Adj x u

def Double (G : SimpleGraph V) (Q : Finset V) :=
  ∃ u v, u ≠ v ∧ Common G Q u ∧ Common G Q v

def Family (G : SimpleGraph V) [DecidableRel G.Adj] (fours : Prop) (allow : Finset V → Prop) :=
  ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ ((Block G R ∧ fours) ∨ (Triple G R ∧ (Double G R ∨ allow R)))


def Cap (G : SimpleGraph V) [DecidableRel G.Adj] := ∀ x, G.degree x ≤ 5

noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] := univ.filter fun v => G.degree v = 5

def Touch (G : SimpleGraph V) (Q : Finset V) (x : V) := x ∉ Q ∧ ∃ q ∈ Q, G.Adj q x

omit [DecidableEq V] in
theorem Triple.low (T : Triple G Q) (c : Cap G) (t : Touch G Q x) : G.degree x ≤ 4 := by
  obtain ⟨o,q,m,e⟩ := t
  by_contra! h
  exact o (T.closed _ m _ (le_antisymm (c x) h) e)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem Common.touch (h : Common G Q u) (ne : Q.Nonempty) : Touch G Q u :=
  ⟨h.1,ne.choose,ne.choose_spec,h.2 _ ne.choose_spec⟩

omit [DecidableEq V] in
theorem Triple.ne (T : Triple G Q) : Q.Nonempty := card_pos.mp (by rw [T.size]; decide)

theorem Triple.outside (T : Triple G Q) (m : x ∈ Q) :
    #(G.neighborFinset x \ Q) = 3 := by
  have eq : G.neighborFinset x ∩ Q = Q.erase x := by
    ext v
    simp only [mem_inter,mem_neighborFinset,mem_erase]
    exact ⟨fun h => ⟨h.1.ne.symm,h.2⟩,fun h => ⟨T.clique m h.2 h.1.symm,h.2⟩⟩
  have h := card_sdiff_add_card_inter (G.neighborFinset x) Q
  rw [eq,card_neighborFinset_eq_degree,T.high x m,card_erase_of_mem m,T.size] at h
  omega

/-- Delete the edges incident with Q, optionally inserting xy. Using
x = y makes no insertion. -/
def peel (G : SimpleGraph V) (Q : Finset V) (x y : V) : SimpleGraph V where
  Adj a b := a ∉ Q ∧ b ∉ Q ∧ (G.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))))
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.imp (fun e => e.symm)
    (fun p => ⟨p.1,p.2.symm.imp And.symm And.symm⟩)⟩⟩
  loopless := ⟨by
    rintro a ⟨_,_,e|⟨n,⟨p,l⟩|⟨p,l⟩⟩⟩
    · exact e.ne rfl
    · exact n (p.symm.trans l)
    exact n (l.symm.trans p)⟩

variable [DecidableRel (peel G Q x y).Adj]

theorem drops (a : V) (tx : Touch G Q x) (ty : Touch G Q y) :
    (peel G Q x y).degree a ≤ G.degree a := by
  let H := peel G Q x y
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  by_cases m : a = x ∨ a = y
  · have t : Touch G Q a := m.elim (fun e => e.symm ▸ tx) (fun e => e.symm ▸ ty)
    obtain ⟨_,q,mq,e⟩ := t
    let b := if a = x then y else x
    have sub : H.neighborFinset a ⊆ insert b ((G.neighborFinset a).erase q) := by
      intro v mv
      have z := (H.mem_neighborFinset _ _).mp mv
      rw [mem_insert,mem_erase,mem_neighborFinset]
      rcases z.2.2 with j|⟨n,⟨l,rfl⟩|⟨l,rfl⟩⟩
      · exact .inr ⟨by rintro rfl; exact z.2.1 mq,j⟩
      · exact .inl (by simp [b,l])
      exact .inl (by simp [b,l,n.symm])
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_erase_add_one ((G.mem_neighborFinset _ _).mpr e.symm)] at h
    exact h
  apply card_le_card
  intro v mv
  rw [mem_neighborFinset] at mv ⊢
  exact mv.2.2.resolve_right fun d => m (d.2.imp And.left And.left)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem isolated (m : u ∈ Q) : (peel G Q x y).degree u = 0 := by
  rw [← card_neighborFinset_eq_degree,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun v h =>
    ((mem_neighborFinset _ _ _).mp h).1 m

omit [DecidableEq V] in
theorem sameHigh (T : Triple G Q) (c : Cap G) (tx : Touch G Q x) (ty : Touch G Q y)
    (m : u ∉ Q) (a : G.degree u = 5) :
    (∀ v, (peel G Q x y).Adj u v ↔ G.Adj u v) ∧ (peel G Q x y).degree u = 5 := by
  have hx := T.low c tx
  have hy := T.low c ty
  have iff (v) : (peel G Q x y).Adj u v ↔ G.Adj u v := by
    refine ⟨fun h => h.2.2.resolve_right ?_,fun e =>
      ⟨m,fun k => m (T.closed v k u a e.symm),.inl e⟩⟩
    rintro ⟨_,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> omega
  refine ⟨iff,?_⟩
  have eq : (peel G Q x y).neighborFinset u = G.neighborFinset u := by
    ext v; rw [mem_neighborFinset,mem_neighborFinset,iff]
  rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree,a]


theorem smaller (T : Triple G Q) (c : Cap G) (tx : Touch G Q x) (ty : Touch G Q y) :
    #(highs (peel G Q x y)) < #(highs G) := by
  apply card_lt_card
  refine ⟨fun a m => mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · have := (mem_filter.mp m).2
    have := drops a tx ty
    have := c a
    omega
  intro h
  obtain ⟨a,m⟩ := T.ne
  have e := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,T.high _ m⟩))).2
  rw [isolated m] at e
  contradiction

/-- The reduction preserves the full neighborhood of every remaining
high, including the single-contact condition at high fours. -/
theorem preserves (T : Triple G Q) (c : Cap G) (tx : Touch G Q x) (ty : Touch G Q y)
    {fours : Prop} {allow : Finset V → Prop} (cov : Family G fours allow) :
    Family (peel G Q x y) fours allow := by
  let H := peel G Q x y
  have old (v) (h : H.degree v = 5) : G.degree v = 5 := le_antisymm (c v) (h ▸ drops v tx ty)
  intro v hv
  have ov := old v hv
  have out : v ∉ Q := by
    intro m
    rw [isolated m] at hv
    contradiction
  obtain ⟨R,m,cl⟩ := cov v ov
  have inR (a) (ma : a ∈ R) : G.degree a = 5 :=
    cl.elim (fun p => p.1.high a ma) (fun p => p.1.high a ma)
  have group : G.IsClique ↑R := cl.elim (fun p => p.1.clique) (fun p => p.1.clique)
  have same (a) (ma : a ∈ R) : (∀ b, H.Adj a b ↔ G.Adj a b) ∧ H.degree a = 5 := by
    apply sameHigh T c tx ty _ (inR _ ma)
    intro l
    have d : a ≠ v := by rintro rfl; contradiction
    exact out (T.closed _ l _ ov (group ma m d))
  have high (a) (ma : a ∈ R) := (same a ma).2
  have clique : H.IsClique ↑R := fun a ma b mb n => ((same a ma).1 b).mpr (group ma mb n)
  have closed (a) (ma : a ∈ R) (b) (hb : H.degree b = 5) (e : H.Adj a b) : b ∈ R := by
    have j := ((same a ma).1 b).mp e
    exact cl.elim (fun p => p.1.closed _ ma _ (old _ hb) j) (fun p => p.1.closed _ ma _ (old _ hb) j)
  refine ⟨R,m,?_⟩
  rcases cl with ⟨p,l⟩|⟨p,dt⟩
  · exact .inl ⟨⟨p.size,high,clique,closed,fun z mz a ma b mb e l =>
      p.single _ mz _ ma _ mb (((same a ma).1 _).mp e.symm).symm (((same b mb).1 _).mp l.symm).symm⟩,l⟩
  refine .inr ⟨⟨p.size,high,clique,closed⟩,dt.imp_left ?_⟩
  rintro ⟨a,b,ne,j,k⟩
  exact ⟨a,b,ne,
    ⟨j.1,fun i mi => ((same i mi).1 _).mpr (j.2 i mi)⟩,
    ⟨k.1,fun i mi => ((same i mi).1 _).mpr (k.2 i mi)⟩⟩

end Reopen.Door.Clear.Tri
