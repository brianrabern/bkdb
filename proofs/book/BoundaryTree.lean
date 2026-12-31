import BoundaryOrbit

/-! # Rooting a tree of two-way links anywhere -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection

inductive Tree (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :
    Finset (Finset V) → Finset V → Prop
  | root : Component G (lo G S) D → Tree G S D {D} ∅
  | add {B : Finset (Finset V)} {L U P : Finset V} {x : V} :
      Tree G S D B L → U ∈ B → P ∉ B → Link G S U P x →
      Tree G S D (insert P B) (insert x L)

theorem passage (e : Link G S U P x) : Passage G S U P x :=
  ⟨e.left,e.right,e.ne,e.port,e.other,e.cover⟩

namespace Tree

theorem mem (t : Tree G S D C L) : D ∈ C := by
  induction t with
  | root => simp
  | add _ _ _ _ h => exact mem_insert_of_mem h

theorem members (t : Tree G S D C L) (i : U ∈ C) : Component G Ll U := by
  induction t with
  | root h => exact (mem_singleton.mp i).symm ▸ h
  | add _ _ _ e h =>
    rcases mem_insert.mp i with rfl|j
    · exact e.right
    exact h j

theorem internal (t : Tree G S D C L) (i : x ∈ L) :
    ∃ U ∈ C, ∃ W ∈ C, Link G S U W x := by
  induction t with
  | root => simp at i
  | add _ j _ e h =>
    rcases mem_insert.mp i with rfl|k
    · exact ⟨_,mem_insert_of_mem j,_,mem_insert_self ..,e⟩
    obtain ⟨A,a,W,b,g⟩ := h k
    exact ⟨_,mem_insert_of_mem a,_,mem_insert_of_mem b,g⟩

theorem misses (t : Tree G S D C L) (p : Component G Ll P) (j : P ∉ C)
    (h : x ∈ ports G Hh P) : x ∉ L := by
  intro i
  obtain ⟨U,k,W,m,e⟩ := t.internal i
  obtain ⟨v,l,a⟩ := degIn_pos_iff.mp (mem_filter.mp h).2
  rcases e.cover _ (p.sub l) a with b|b
  · exact j ((e.left.unique p b l) ▸ k)
  exact j ((e.right.unique p b l) ▸ m)

theorem prepend (t : Tree G S D C L) (j : P ∉ C) (e : Link G S D P x) :
    Tree G S P (insert P C) (insert x L) := by
  induction t with
  | root =>
    rw [pair_comm]
    exact .add (.root e.right) (by simp) (by simp [e.ne]) e.rev
  | @add B T U W y _ i _ f h =>
    simp only [mem_insert,not_or] at j
    rw [insert_comm P,insert_comm x]
    exact .add (h j.2) (mem_insert_of_mem i) (by simp_all [Ne.symm j.1]) f

theorem reroot (t : Tree G S D C L) (j : P ∈ C) : Tree G S P C L := by
  induction t generalizing P with
  | root h => rw [mem_singleton.mp j]; exact .root h
  | add _ i n f h =>
    rcases mem_insert.mp j with rfl|k
    · exact (h i).prepend n f
    exact .add (h k) i n f

/-- The same reduced graph works for every choice of the missing component. -/
theorem restores (t : Tree G S D C L) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) :
    Restores G (S \ D) (outside S C \ L) := by
  induction t with
  | root =>
    rw [show outside S {D} = S \ D by simp [outside],sdiff_empty]
    exact ⟨Subset.rfl,fun c h => ⟨c,h,fun _ _ => rfl⟩⟩
  | @add B T U W z tree i j e h =>
    have inc : W ⊆ outside S B \ T := by
      intro v m
      refine mem_sdiff.mpr ⟨still e.right (fun _ => tree.members) j m,fun n => ?_⟩
      obtain ⟨_,_,_,_,f⟩ := tree.internal n
      exact (mem_sdiff.mp (mem_filter.mp f.port).1).2 (e.right.sub m)
    have eq : outside S (insert W B) \ insert z T = ((outside S B \ T) \ W).erase z := by
      ext v
      simp only [out_iff,mem_insert,mem_sdiff,mem_erase]
      grind
    rw [eq]
    apply h.trans
    have g := (passage e).free two
    have sub : outside S B \ T ⊆ S \ U :=
      fun _ m => let k := out_iff.mp (mem_sdiff.mp m).1; mem_sdiff.mpr ⟨k.1,k.2 _ i⟩
    have a := mem_sdiff.mp (mem_filter.mp e.port).1
    have r : z ∈ outside S B \ T :=
      mem_sdiff.mpr ⟨out_iff.mpr ⟨a.1,fun _ b n => a.2 ((tree.members b).sub n)⟩,
        tree.misses e.right j e.other⟩
    exact peel_step (sub.trans sdiff_subset) e.right.sub inc e.right.nonempty
      ⟨mem_sdiff.mpr ⟨r,fun m => a.2 (e.right.sub m)⟩,
        (degIn_mono (sdiff_subset_sdiff sub (Subset.refl W)) _).trans g.2⟩ e.second

theorem high (t : Tree G S D C L) (i : v ∈ Hh) (j : v ∉ L) :
    v ∈ outside S C \ L :=
  mem_sdiff.mpr ⟨out_iff.mpr ⟨(mem_sdiff.mp i).1,
    fun _ k m => (mem_sdiff.mp i).2 ((t.members k).sub m)⟩,j⟩

end Tree

theorem spanning (t : Terminal G S C) (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) : ∃ D L, Tree G S D C L := by
  obtain ⟨D,i⟩ := t.some
  let A := C.powerset.filter fun B => ∃ L, Tree G S D B L
  obtain ⟨B,m,h⟩ := exists_max_image A Finset.card ⟨{D},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr i),_,.root (t.members _ i)⟩⟩
  obtain ⟨k,L,r⟩ := mem_filter.mp m
  have s := mem_powerset.mp k
  by_cases eq : B = C
  · exact ⟨_,_,eq ▸ r⟩
  obtain ⟨x,j⟩ := internal_nonempty t (show B ⊂ C from ⟨s,
    fun l => eq (Subset.antisymm s l)⟩) r.mem
  obtain ⟨_,U,u,W,w,n,e⟩ := mem_filter.mp j
  have f := e.both crit deg tri (t.paths _ (s u) _ w) (t.paths _ w _ (s u))
  have le := h (insert W B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset w s),
    _,r.add u n f⟩)
  rw [card_insert_of_notMem n] at le
  omega

end ReturnTree
end ThreeEdges.Boundary
