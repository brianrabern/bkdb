import BoundaryEndLock

/-! # Use the same four arrivals with any choice of attachment -/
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

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

theorem Tree.lists (t : Tree G S D C L) (p : Component G Ll P) (j : P ∉ C) :
    ListCol G P (palette G Hh c) ↔ ListCol G P (palette G (rest S C L P) c) := by
  have eq (v) (i : v ∈ P) : anchors G (rest S C L P) v = anchors G Hh v := by
    ext u
    rw [mem_anchors,mem_anchors]
    constructor
    · rintro ⟨m,h⟩
      have k := mem_sdiff.mp m
      exact ⟨mem_sdiff.mpr ⟨(out_iff.mp (mem_sdiff.mp k.1).1).1,
        fun a => k.2 (p.closed _ i _ a h)⟩,h⟩
    rintro ⟨m,h⟩
    have a := t.misses p j (mem_filter.mpr ⟨m,degIn_pos_iff.mpr ⟨v,i,h.symm⟩⟩)
    exact ⟨mem_sdiff.mpr ⟨t.high m a,fun g => (mem_sdiff.mp m).2 (p.sub g)⟩,h⟩
  constructor <;> rintro ⟨f,h,g⟩ <;> refine ⟨f,fun v i => ?_,g⟩ <;>
    simpa only [palette,eq v i] using h _ i

abbrev domain (S : Finset V) (C : Finset (Finset V)) (L P : Finset V) (x : V) :=
  rest S C (insert x L) P

theorem end_trials (t : Terminal G S C) (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (r : EndTree G S D L C) (j : P ∉ C) (p : Component G Ll P) (col : FourOn G (S \ D) c)
    (send : ∀ y ∈ T, ∃ U ∈ C, Passage G S U P y) :
    TrialsAt G Hh P T (endsIn G S C D) (domain S C L P) c := by
  have d := t.members D r.mem
  have two := fun v i => (tri v i).le
  have base : Base G S D := ⟨m.crit,d.sub,d.nonempty,two⟩
  have sol := boundary_sol d p (fun h => j (h ▸ r.mem)) col
  have sub : T ⊆ Hh := by
    intro y i
    obtain ⟨_,_,e⟩ := send _ i
    exact (mem_filter.mp e.port).1
  have q (x) (i : x ∈ endsIn G S C D) : FourOn G (domain S C L P x) c :=
    smaller col (sdiff_subset.trans ((r.grow i).restores two).sub)
  have keep (x) (i : x ∈ endsIn G S C D) : T ⊆ domain S C L P x := by
    intro y l
    obtain ⟨U,u,e⟩ := send _ l
    exact ((r.grow i).reroot u).kept e j
  refine ⟨r.some,low_piece p,smaller col (fun _ i => base.outside i),sol,sub,q,keep,?_,?_⟩
  · intro x i y k v l e z a n g
    obtain ⟨U,u,f⟩ := send _ l
    have h := mem_sdiff.mp a
    have b := out_iff.mp (mem_sdiff.mp h.1).1
    have hz : z ∈ Hh := mem_sdiff.mpr ⟨b.1,fun w => (f.cover _ w g).elim (b.2 _ u) h.2⟩
    exact m.cluster _ _ _ (high m (sub k)) (high m hz) (high m (sub l)) n e g.symm
  intro x i y l
  obtain ⟨U,u,e⟩ := send _ l
  have a := (r.grow i).reroot u
  have resp := (t.cross m.degree tri u j e).2.2
  obtain ⟨b,n,v,fail⟩ := a.veto m.crit two (a.no_gain m.crit two j u e resp) e j
    (q x i) ((a.lists p j).mp sol)
  exact ⟨b,n,v,fun h => fail _ v (update_self ..) (fun _ _ k => by rw [update_of_ne k])
    ((a.lists p j).mp h)⟩

theorem end_reply (t : Terminal G S C) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (r : EndTree G S D L C) (j : P ∉ C) (p : Component G Ll P)
    (i : y ∈ entry G S C D) (sol : ListCol G P (palette G Hh f))
    (fix : ∀ z ∈ ports G Hh D, z ≠ y → f z = c z)
    (k : x ∈ endsIn G S C D) (q : FourOn G (domain S C L P x) f) :
    Reply G S D c y x (f y) := by
  have e := r.grow k
  have d := t.members D r.mem
  have mem (v) (a : v ∈ ports G Hh D) (n : v ≠ x) : v ∈ domain S C L P x := by
    have l := (mem_filter.mp a).1
    exact mem_sdiff.mpr ⟨e.high l (by simp [n,r.off d a]),fun g => (mem_sdiff.mp l).2 (p.sub g)⟩
  obtain ⟨g,l,h⟩ := finish_piece (R := outside S C \ insert x L) (P := P) q ((e.lists p j).mp sol)
  obtain ⟨u,w,z⟩ := (e.restores two).back _ l
  have same (v) (a : v ∈ ports G Hh D) (n : v ≠ x) : u v = f v :=
    (z v (mem_sdiff.mp (mem v a n)).1).trans (h v (mem v a n))
  have b := mem_sdiff.mp i
  exact ⟨u,w,same y b.1 (fun a => b.2 (a ▸ k)),fun v a n o => (same v a n).trans (fix _ a o)⟩

end ReturnTree
end ThreeEdges.Boundary
