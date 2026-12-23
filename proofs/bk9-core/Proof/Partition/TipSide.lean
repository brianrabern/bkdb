import Partition.TwoTips

/-! # A353 v2 V §3. Effect of replacing one vertex of an isolated four by both tips -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {P B C : Finset V} {a b p : V}

/-- The four P is a whole counted component of the opposite side. -/
structure TipSide (G : SimpleGraph V) (B P : Finset V) (a b : V) : Prop where
  four : G.IsNClique 4 P
  whole : P ∈ Partition.counted G B
  left : Completes G P a
  right : Completes G P b
  fresh : a ∉ B
  out : b ∉ B
  diff : a ≠ b
  miss : ¬ G.Adj a b

def receive (B : Finset V) (p a b : V) := insert a (insert b (B.erase p))

namespace TipSide

theorem sub (s : TipSide G B P a b) : P ⊆ B := (mem_counted.mp s.whole).1

theorem closed (s : TipSide G B P a b) : Closed G B P := (mem_counted.mp s.whole).2.2

theorem no_root (s : TipSide G B P a b) (hp : p ∈ P)
    (hc : C ∈ counted G (receive B p a b)) : a ∉ C ∧ b ∉ C := by
  obtain ⟨_,tree,closed⟩ := mem_counted.mp hc
  have aa : a ∈ receive B p a b := mem_insert_self _ _
  have bb : b ∈ receive B p a b := mem_insert_of_mem (mem_insert_self _ _)
  have sub : P.erase p ⊆ receive B p a b := fun _ hv =>
    mem_insert_of_mem (mem_insert_of_mem (erase_subset_erase _ s.sub hv))
  have tri : G.IsNClique 3 (P.erase p) := s.four.erase_of_mem hp
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (P.erase p).card by rw [tri.card_eq]; decide)
  have no : u ∉ C := by
    intro uc
    have qa := tri.insert (a := a) fun _ hv => s.left _ (mem_erase.mp hv).2
    have qb := tri.insert (a := b) fun _ hv => s.right _ (mem_erase.mp hv).2
    have au : u ∈ insert a (P.erase p) := mem_insert_of_mem hu
    have bu : u ∈ insert b (P.erase p) := mem_insert_of_mem hu
    have eq := tree.fours qa qb
      (clique_closed closed (insert_subset aa sub) qa.isClique au uc)
      (clique_closed closed (insert_subset bb sub) qb.isClique bu uc) au bu
    have mem : a ∈ insert b (P.erase p) := eq ▸ mem_insert_self a _
    exact s.left.outside (mem_erase.mp ((mem_insert.mp mem).resolve_left s.diff)).2
  exact ⟨fun ac => no (closed _ ac _ (sub hu) (s.left _ (mem_erase.mp hu).2)),
    fun bc => no (closed _ bc _ (sub hu) (s.right _ (mem_erase.mp hu).2))⟩

theorem survives (s : TipSide G B P a b) (hp : p ∈ P) :
    counted G (receive B p a b) ⊆ (counted G B).erase P := by
  intro C hc
  obtain ⟨aout,bout⟩ := s.no_root hp hc
  obtain ⟨cs,tree,closed⟩ := mem_counted.mp hc
  have inc : C ⊆ B.erase p := by
    intro u hu
    have rest := (mem_insert.mp (cs hu)).resolve_left fun e => aout (e ▸ hu)
    exact (mem_insert.mp rest).resolve_left fun e => bout (e ▸ hu)
  refine mem_erase.mpr ⟨fun e => notMem_erase _ _ (inc (e.symm ▸ hp)),
    mem_counted.mpr ⟨inc.trans (erase_subset _ _),tree,?_⟩⟩
  intro u hu v hv adj
  by_cases vp : v = p
  · subst v
    have up := s.closed _ hp _ (mem_erase.mp (inc hu)).2 adj.symm
    exact (aout (closed _ hu _ (mem_insert_self _ _) (s.left _ up).symm)).elim
  exact closed _ hu _ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨vp,hv⟩))) adj

theorem uncounted (s : TipSide G B P a b) (hp : p ∈ P)
    (eq : (counted G (receive B p a b)).card + 1 = (counted G B).card)
    (hc : C ∈ counted G B) {u : V} (uc : u ∈ C) (out : u ∉ P) :
    ¬ G.Adj a u ∧ ¬ G.Adj b u := by
  have all := eq_of_subset_of_card_le (s.survives hp) (by rw [card_erase_of_mem s.whole]; omega)
  have after : C ∈ counted G (receive B p a b) := by
    rw [all]
    exact mem_erase.mpr ⟨fun e => out (e ▸ uc),hc⟩
  obtain ⟨aout,bout⟩ := s.no_root hp after
  have cl := (mem_counted.mp after).2.2
  exact ⟨fun e => aout (cl _ uc _ (mem_insert_self _ _) e.symm),
    fun e => bout (cl _ uc _ (mem_insert_of_mem (mem_insert_self _ _)) e.symm)⟩

variable [DecidableRel G.Adj]

theorem free_one (s : TipSide G B P a b) (hp : p ∈ P)
    (free : Free G B) {u : V} (limit : degIn G (B \ P) u ≤ 1) :
    Free G (insert u (B.erase p)) := by
  by_contra no
  obtain ⟨Q,sub,q⟩ := four_of_activation (free.mono (erase_subset _ _)) no
  have inc : Q ⊆ B.erase p := sub.trans (filter_subset _ _)
  by_cases sep : Disjoint Q P
  · have cap : Q.card ≤ degIn G (B \ P) u := card_le_card (fun _ hv =>
      mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp (inc hv)).2,disjoint_left.mp sep hv⟩,
      (mem_anchors.mp (sub hv)).2⟩)
    rw [q.card_eq] at cap
    omega
  obtain ⟨v,vq,vp⟩ := not_disjoint_iff.mp sep
  have inside := clique_closed s.closed (inc.trans (erase_subset _ _)) q.isClique vq vp
  have le := card_le_card (show Q ⊆ P.erase p from fun _ hv =>
    mem_erase.mpr ⟨(mem_erase.mp (inc hv)).1,inside hv⟩)
  rw [q.card_eq,card_erase_of_mem hp,s.four.card_eq] at le
  omega

theorem free (s : TipSide G B P a b) (hp : p ∈ P) (old : Free G B)
    (ca : degIn G (B \ P) a ≤ 1) (cb : degIn G (B \ P) b ≤ 1) :
    Free G (receive B p a b) := by
  intro Q sub q
  have mem := five_mem (s.free_one hp old cb) sub q
  have inc : Q ⊆ insert a (B.erase p) := by
    intro u hu
    rcases mem_insert.mp (sub hu) with rfl | other
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_insert.mp other).resolve_left fun e =>
      s.miss (q.isClique mem (e ▸ hu) s.diff))
  exact s.free_one hp old ca Q inc q

theorem edge_change (s : TipSide G B P a b) (hp : p ∈ P) :
    edges G (receive B p a b) =
      edges G B + 3 + degIn G (B \ P) a + degIn G (B \ P) b := by
  have bp := s.sub hp
  have row : anchors G B p = P.erase p := by
    apply Subset.antisymm
    · intro u hu
      obtain ⟨ub,e⟩ := mem_anchors.mp hu
      exact mem_erase.mpr ⟨e.ne.symm,s.closed _ hp _ ub e⟩
    intro u hu
    obtain ⟨ne,up⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨s.sub up,s.four.isClique hp up ne.symm⟩
  have three : degIn G B p = 3 := by rw [degIn,row,card_erase_of_mem hp,s.four.card_eq]
  have sides : B.erase p = P.erase p ∪ (B \ P) := by
    ext u
    have le : u ∈ P → u ∈ B := fun h => s.sub h
    simp only [mem_erase,mem_sdiff,mem_union]
    grind
  have tip (u : V) (cu : Completes G P u) :
      degIn G (B.erase p) u = 3 + degIn G (B \ P) u := by
    have inc : anchors G (P.erase p) u = P.erase p := Subset.antisymm (filter_subset _ _)
      (fun _ hv => mem_anchors.mpr ⟨hv,cu _ (mem_erase.mp hv).2⟩)
    rw [sides,degIn_union (disjoint_sdiff.mono_left (erase_subset _ _)),degIn,inc,
      card_erase_of_mem hp,s.four.card_eq]
  have bf : b ∉ B.erase p := fun h => s.out (mem_erase.mp h).2
  have af : a ∉ insert b (B.erase p) := fun h =>
    s.fresh (mem_erase.mp ((mem_insert.mp h).resolve_left s.diff)).2
  have ae : degIn G (insert b (B.erase p)) a = degIn G (B.erase p) a := by
    simp [degIn,anchors,filter_insert,s.miss]
  rw [receive,edges_insert af,edges_insert bf,ae,tip a s.left,tip b s.right,
    edges_erase bp,three]
  omega

end TipSide
end BK9.V3.Partition
