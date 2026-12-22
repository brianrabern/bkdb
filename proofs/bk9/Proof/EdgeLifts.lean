import TerminalFamily

/-! # Incidences between contracted marks lift uniquely to the original graph

The first argument of a relation is the new vertex. The second argument
is a preimage in the original graph. Distinct adjacent preimages cannot
collapse to the same edge.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G J K : SimpleGraph V} {S A B T : Finset V}
    {x y u v : V} {p q r : V → V → Prop}

structure EdgeLifts (G : SimpleGraph V) (S : Finset V) (K : SimpleGraph V) (B : Finset V)
    (p : V → V → Prop) : Prop where
  sub : ∀ u ∈ B, ∀ a, p u a → a ∈ S
  edge : ∀ u ∈ B, ∀ v ∈ B, K.Adj u v ↔ ∃ a b, p u a ∧ p v b ∧ G.Adj a b
  unique : ∀ u ∈ B, ∀ v ∈ B, ∀ a b c d, p u a → p v b → G.Adj a b →
    p u c → p v d → G.Adj c d → a = c ∧ b = d

omit [DecidableEq V] in
theorem EdgeLifts.compose (f : EdgeLifts G S J A p) (g : EdgeLifts J A K B q)
    (eq : ∀ u ∈ B, ∀ a, r u a ↔ ∃ i, q u i ∧ p i a) : EdgeLifts G S K B r := by
  refine ⟨?_,?_,?_⟩
  · intro u hu a ha
    obtain ⟨i,ui,ia⟩ := (eq _ hu _).mp ha
    exact f.sub i (g.sub _ hu _ ui) a ia
  · intro u hu v hv
    rw [g.edge _ hu _ hv]
    constructor
    · rintro ⟨i,j,ui,vj,adj⟩
      obtain ⟨a,b,ia,jb,e⟩ := (f.edge _ (g.sub _ hu _ ui) _ (g.sub _ hv _ vj)).mp adj
      exact ⟨a,b,(eq _ hu _).mpr ⟨i,ui,ia⟩,(eq _ hv _).mpr ⟨j,vj,jb⟩,e⟩
    · rintro ⟨a,b,ua,vb,e⟩
      obtain ⟨i,ui,ia⟩ := (eq _ hu _).mp ua
      obtain ⟨j,vj,jb⟩ := (eq _ hv _).mp vb
      exact ⟨i,j,ui,vj,(f.edge _ (g.sub _ hu _ ui) _ (g.sub _ hv _ vj)).mpr ⟨a,b,ia,jb,e⟩⟩
  · intro u hu v hv a b c d ua vb ab uc vd cd
    obtain ⟨i,ui,ia⟩ := (eq _ hu _).mp ua
    obtain ⟨j,vj,jb⟩ := (eq _ hv _).mp vb
    obtain ⟨k,uk,kc⟩ := (eq _ hu _).mp uc
    obtain ⟨l,vl,ld⟩ := (eq _ hv _).mp vd
    have ij := (f.edge _ (g.sub _ hu _ ui) _ (g.sub _ hv _ vj)).mpr ⟨a,b,ia,jb,ab⟩
    have kl := (f.edge _ (g.sub _ hu _ uk) _ (g.sub _ hv _ vl)).mpr ⟨c,d,kc,ld,cd⟩
    obtain ⟨rfl,rfl⟩ := g.unique _ hu _ hv _ _ _ _ ui vj ij uk vl kl
    exact f.unique _ (g.sub _ hu _ ui) _ (g.sub _ hv _ vj) _ _ _ _ ia jb ab kc ld cd

/-- Preimages of a retained vertex when identifying the two tips. -/
def tipRep (x y u a : V) := a = u ∨ (u = x ∧ a = y)

namespace LowTriangle
variable [DecidableRel G.Adj] (d : LowTriangle G S T x y) (h : CriticalOn G S)
include d h

theorem edge_lifts : EdgeLifts G S (reduced G S T x y) (insert x (rest S T x y))
    (tipRep x y) := by
  have j := d.reverse_join h
  have out {u : V} (hu : u ∈ rest S T x y) : u ≠ x := fun e => j.x_out (e ▸ hu)
  have same {a b : V} (ha : tipRep x y x a) (hb : tipRep x y x b) : ¬ G.Adj a b := by
    rcases ha with rfl | ⟨_,rfl⟩ <;> rcases hb with rfl | ⟨_,rfl⟩
    · exact fun e => e.ne rfl
    · exact d.missing
    · exact fun e => d.missing e.symm
    · exact fun e => e.ne rfl
  have one {a b v : V} (hv : v ∈ rest S T x y) (ha : tipRep x y x a)
      (hb : tipRep x y x b) (e : G.Adj a v) (f : G.Adj b v) : a = b := by
    rcases ha with rfl | ⟨_,rfl⟩ <;> rcases hb with rfl | ⟨_,rfl⟩
    · rfl
    · exact (j.separate _ hv e f).elim
    · exact (j.separate _ hv f e).elim
    · rfl
  have fixed {a u : V} (hu : u ∈ rest S T x y) (ha : tipRep x y u a) : a = u :=
    ha.resolve_right fun e => out hu e.1
  refine ⟨?_,?_,?_⟩
  · rintro u hu a (rfl | ⟨_,rfl⟩)
    · exact (insert_subset d.hx sdiff_subset) hu
    · exact d.hy
  · intro i hi k hk
    rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hk with rfl | b
    · exact iff_of_false (fun e => e.ne rfl) (by rintro ⟨_,_,hx,hy,e⟩; exact same hx hy e)
    · rw [j.split _ b]
      simp [tipRep,out b,or_and_right,exists_or]
    · rw [adj_comm,j.split _ a]
      simp [tipRep,out a,or_and_right,and_or_left,exists_or,adj_comm (G := G) i]
    · rw [j.interior _ a _ b]
      simp [tipRep,out a,out b]
  · intro i hi k hk a b c w ia kb ab ic kw cw
    rcases mem_insert.mp hi with rfl | l <;> rcases mem_insert.mp hk with rfl | r
    · exact (same ia kb ab).elim
    · obtain rfl := fixed r kb
      obtain rfl := fixed r kw
      exact ⟨one r ia ic ab cw,rfl⟩
    · obtain rfl := fixed l ia
      obtain rfl := fixed l ic
      exact ⟨rfl,one l kb kw ab.symm cw.symm⟩
    · exact ⟨(fixed l ia).trans (fixed l ic).symm,(fixed r kb).trans (fixed r kw).symm⟩

end LowTriangle
end BK9.V3
