import BoundaryTree

/-! # Three independent arrivals force a gain of a spare colour -/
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

def Veto (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V)
    (c : V → ℕ) (y : V) (a : ℕ) :=
  c y ≠ a ∧ FourOn G R (update c y a) ∧
    ∀ d, FourOn G R d → d y = a → (∀ v ∈ R, v ≠ y → (c v = a ↔ d v = a)) →
      ¬ListCol G P (palette G R d)

theorem no_three_veto (p : Piece G R P) (s : T.card = 3) (inc : T ⊆ R)
    (ind : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (col : FourOn G R c) (sol : ListCol G P (palette G R c))
    (all : ∀ f, FourOn G R f → ListCol G P (palette G R f) →
      ∀ y ∈ T, ∃ a, Veto G R P f y a) : False := by
  apply no_orbit p s inc col sol
  intro f h l
  choose! d u using all f h l
  have q := independent_moves inc ind h (d := d) (fun x i => (u x i).2.1)
  refine ⟨_,q,fun _ m => ite_eq_right m,?_,?_⟩
  · rintro ⟨x,i,g⟩
    have diff (y) (j : y ∈ T) : f y ≠ d y := (u y j).1
    have bad (y) (j : y ∈ T) : ¬ListCol G P (palette G R (update f y (d y))) :=
      (u y j).2.2 _ (u y j).2.1 (update_self ..) (fun _ _ n => by rw [update_of_ne n])
    have ok := (Score.three_moves p h.bound l s (fun _ j => by
      simpa [together,j] using q.bound _ (inc j)) bad).1
    apply (u x i).2.2 _ q (ite_eq_left i) _ ok
    intro v _ n
    by_cases m : v ∈ T
    · have k := g v m n
      simp only [together,ite_eq_left m,ite_eq_left i] at k ⊢
      tauto
    simp [together,m]
  intro y j
  rw [show together T f d y = d y from ite_eq_left j]
  exact ⟨(u y j).1,(u y j).2.2 _ (u y j).2.1 (update_self ..)
    (fun _ _ n => by rw [update_of_ne n])⟩

abbrev rest (S : Finset V) (C : Finset (Finset V)) (L P : Finset V) :=
  (outside S C \ L) \ P

theorem Tree.kept (t : Tree G S D C L) (e : Passage G S D P y) (j : P ∉ C) :
    y ∈ rest S C L P := by
  have i := (mem_filter.mp e.port).1
  exact mem_sdiff.mpr ⟨t.high i (t.misses e.right j e.other),fun n =>
    (mem_sdiff.mp i).2 (e.right.sub n)⟩

def Gained (G : SimpleGraph V) [DecidableRel G.Adj] (S D L : Finset V) (y : V) :=
  ∃ (c d : V → ℕ) (a : ℕ), FourOn G (S \ D) c ∧ FourOn G (S \ D) d ∧
    FourOn G (hi G S) (update c y a) ∧ c y ≠ a ∧ d y = a ∧
    ∀ v ∈ hi G S, v ∉ L → v ≠ y → (c v = a ↔ d v = a)

theorem Tree.veto (t : Tree G S D C L) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (deny : ¬Gained G S D L y)
    (e : Passage G S D P y) (j : P ∉ C)
    (col : FourOn G (rest S C L P) c)
    (sol : ListCol G P (palette G (rest S C L P) c)) :
    ∃ a, Veto G (rest S C L P) P c y a := by
  let R := rest S C L P
  have ext (f) (q : FourOn G R f) (s : ListCol G P (palette G R f)) :
      ∃ g, FourOn G (S \ D) g ∧ ∀ v ∈ R, g v = f v := by
    obtain ⟨d,u,h⟩ := finish_piece q s
    obtain ⟨g,l,b⟩ := (t.restores two).back d u
    exact ⟨_,l,fun v k => (b v (mem_sdiff.mp k).1).trans (h v k)⟩
  obtain ⟨g,l,b⟩ := ext c col sol
  have base : Base G S D := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  have i := (mem_filter.mp e.port).1
  obtain ⟨a,n,z⟩ := base.choice l i
  have h := t.kept e j
  have u := z.bound _ i
  rw [update_self] at u
  refine ⟨a,by rwa [← b _ h],repaint col u ?_,?_⟩
  · intro v m adj
    have p := mem_sdiff.mp m
    have w := out_iff.mp (mem_sdiff.mp p.1).1
    have hi' : v ∈ Hh := mem_sdiff.mpr ⟨w.1,fun k =>
      (e.cover _ k adj).elim (w.2 _ t.mem) p.2⟩
    have k := z.valid _ i _ hi' adj
    rw [update_self,update_of_ne adj.ne.symm,b v m] at k
    exact k.symm
  intro d q m o s
  obtain ⟨f,k,l'⟩ := ext d q s
  refine deny ⟨g,f,a,l,k,z,n,(l' _ h).trans m,?_⟩
  intro v p out neq
  have w : v ∈ R := mem_sdiff.mpr ⟨t.high p out,fun g =>
    (mem_sdiff.mp p).2 (e.right.sub g)⟩
  rw [b _ w,l' _ w]
  exact o v w neq

theorem Tree.gained (t : Tree G S D C L) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (j : P ∉ C) (s : T.card = 3) (sep : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (send : ∀ y ∈ T, ∃ W ∈ C, Passage G S W P y ∧ Responsive G W y) :
    ∃ y ∈ T, ∃ U ∈ C, Passage G S U P y ∧ Responsive G U y ∧ Gained G S U L y := by
  by_contra no
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨W,m,e,_⟩ := send _ i
  have inc : P ⊆ outside S C \ L := by
    intro v u
    refine mem_sdiff.mpr ⟨still e.right (fun _ => t.members) j u,fun k => ?_⟩
    obtain ⟨_,_,_,_,f⟩ := t.internal k
    exact (mem_sdiff.mp (mem_filter.mp f.port).1).2 (e.right.sub u)
  have base : Base G S W := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  obtain ⟨c,h⟩ := base.start
  have sub := ((t.reroot m).restores two).sub
  have col := smaller h sub
  have sol : ListCol G P (palette G (rest S C L P) c) := by
    refine ⟨c,fun v l => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (inc l)),?_⟩,
      fun _ l _ k => col.valid _ (inc l) _ (inc k)⟩
    intro g
    obtain ⟨u,b,o⟩ := mem_image.mp g
    exact col.valid _ (inc l) _ (mem_sdiff.mp (mem_anchors.mp b).1).1 (mem_anchors.mp b).2 o.symm
  have piece : Piece G (rest S C L P) P := by
    refine ⟨e.right.nonempty,e.right.conn,fun v l => ?_⟩
    exact (Nat.add_le_add_left (degIn_mono (G := G)
      (sdiff_subset_sdiff sub (Subset.refl P)) v) _).trans (e.piece.2.cap _ l)
  apply no_three_veto piece s _ sep (smaller col sdiff_subset) sol
  · intro f u g y k
    obtain ⟨U,o,l,r⟩ := send y k
    exact (t.reroot o).veto crit two (fun a => no ⟨y,k,U,o,l,r,a⟩) l j u g
  intro y k
  obtain ⟨U,o,l,_⟩ := send y k
  exact (t.reroot o).kept l j

#print axioms Tree.gained
end ReturnTree
end ThreeEdges.Boundary
