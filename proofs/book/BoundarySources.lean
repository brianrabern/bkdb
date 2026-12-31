import BoundaryParallelBound

/-! # A component receiving only single contacts needs two different sources -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

open ThreeEdges.Cut

theorem no_full_bundle (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (d : Component G Ll D) (big : (Hh).Nonempty)
    (all : ∀ x ∈ ports G Hh D, Passage G S D P x ∧ degIn G D x = 1) : False := by
  let T := ports G Hh D
  have sub : T ⊆ Hh := filter_subset ..
  have two := fun v i => (tri v i).le
  have b : Base G S D := ⟨m.crit,d.sub,d.nonempty,two⟩
  obtain ⟨x,i⟩ := big
  have inc : D ⊂ S := ⟨d.sub.trans low_sub,fun k =>
    (mem_sdiff.mp i).2 (d.sub (k (mem_sdiff.mp i).1))⟩
  have upper : crossing G (S \ D) D ≤ T.card := by
    rw [← card_cutEdges]
    apply card_le_card_of_injOn Prod.fst
    · intro e j
      obtain ⟨l,h,r⟩ := mem_cutEdges.mp j
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp l).1,fun g =>
        (mem_sdiff.mp l).2 (d.closed _ h _ g r.symm)⟩,degIn_pos_iff.mpr ⟨_,h,r⟩⟩
    intro e j f k eq
    obtain ⟨l,h,r⟩ := mem_cutEdges.mp j
    obtain ⟨_,u,v⟩ := mem_cutEdges.mp k
    change e.1 = f.1 at eq
    have g : e.1 ∈ T := mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp l).1,fun a =>
        (mem_sdiff.mp l).2 (d.closed _ h _ a r.symm)⟩,degIn_pos_iff.mpr ⟨_,h,r⟩⟩
    have n : (anchors G D e.1).card = 1 := (all _ g).2
    rw [← eq] at v
    exact Prod.ext eq (card_le_one.mp n.le _ (mem_anchors.mpr ⟨h,r⟩) _ (mem_anchors.mpr ⟨u,v⟩))
  have lower : 4 ≤ crossing G (S \ D) D := by
    rw [crossing_comm]
    exact m.crit.cut_sdiff inc d.nonempty
  obtain ⟨le,mate⟩ := parallel_bound m tri (T := T) (fun x j => (all x j).1)
  have sz : T.card = 4 := by omega
  have four : crossing G (S \ D) D = 4 := by omega
  obtain ⟨y,j⟩ := card_pos.mp (show 0 < T.card by omega)
  have e := (all _ j).1
  obtain ⟨c,col⟩ := b.start
  have edge (v) (h : v ∈ T) : ∃ u, (v,u) ∈ cutEdges G (S \ D) D := by
    obtain ⟨u,l,r⟩ := degIn_pos_iff.mp (mem_filter.mp h).2
    exact ⟨u,mem_cutEdges.mpr ⟨b.outside (sub h),l,r⟩⟩
  have inj : Set.InjOn c ↑T := by
    have cov := (sdiff_union_of_subset inc.1).symm
    rcases m.crit.four_cut cov four disjoint_sdiff.symm ⟨x,b.outside i⟩ d.nonempty with h|h
    · obtain ⟨z,k,o⟩ := mate sz _ j
      obtain ⟨v,r⟩ := edge _ j
      obtain ⟨u,s⟩ := edge _ k
      exact (col.valid _ (b.outside (sub j)) _ (b.outside (sub k)) o (h.1 c col _ r _ s)).elim
    intro v a w g eq
    obtain ⟨u,r⟩ := edge _ a
    obtain ⟨t,s⟩ := edge _ g
    exact congrArg Prod.fst (h.2 c col r s eq)
  let B := (S \ D) \ P
  have ext : FourOn G B c := ⟨fun _ l => col.bound _ (mem_sdiff.mp l).1,
    fun _ l _ k => col.valid _ (mem_sdiff.mp l).1 _ (mem_sdiff.mp k).1⟩
  have sol : ListCol G P (palette G B c) := by
    refine ⟨c,fun v l => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (e.piece.1 l)),?_⟩,
      fun _ l _ k => col.valid _ (e.piece.1 l) _ (e.piece.1 k)⟩
    intro h
    obtain ⟨u,r,o⟩ := mem_image.mp h
    exact col.valid v (e.piece.1 l) u (mem_sdiff.mp (mem_anchors.mp r).1).1
      (mem_anchors.mp r).2 o.symm
  obtain ⟨a,l,preserve⟩ := Score.preserve_class e.piece.2 ext.bound sol
  have full : T.image c = range 4 := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => mem_range.mpr
      (col.bound _ (b.outside (sub h))))
    rw [card_image_iff.mpr inj,card_range,sz]
  obtain ⟨v,h,r⟩ := mem_image.mp (show a ∈ T.image c by rw [full]; exact mem_range.mpr l)
  obtain ⟨z,k,o⟩ := mate sz _ h
  have u := (all _ h).1.free two
  have t := (all _ k).1
  have g := t.free two
  obtain ⟨a',n,q⟩ := spare ext z g.2
  have diff := q.valid _ u.1 _ g.1 o
  rw [update_of_ne o.ne,update_self,r] at diff
  have miss := ext.valid _ u.1 _ g.1 o
  rw [r] at miss
  have success := preserve _ q.bound (fun w _ => by
    by_cases j : w = z
    · subst w; simp [Ne.symm miss,Ne.symm diff]
    rw [update_of_ne j])
  have resp : Responsive G D z := by
    by_contra no
    obtain ⟨i,j,n,eq,_⟩ := (t.asymmetric m.degree tri no).1
    have count : (anchors G D z).card = 1 := (all z k).2
    rw [eq,card_pair n] at count
    contradiction
  have pin := (t.sensitive m.crit resp).pinned col g.1 q success (ext.bound _ g.1)
    (fun w _ i => by rw [update_of_ne i])
  exact n (by simpa using (pin.mp rfl).symm)

theorem Terminal.two_sources {A : Finset (Finset V)} (t : Terminal G S A)
    (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (big : (Hh).Nonempty)
    (pair : TwoPieces G S) (s : A = {D}) (P : Finset V) :
    ∃ x, ∃ Q, Q ≠ P ∧ Passage G S D Q x := by
  subst A
  have i := mem_singleton_self D
  have d := t.members _ i
  by_contra! no
  apply no_full_bundle (P := P) m tri d big
  intro x h
  obtain ⟨Q,e⟩ := pair.at_port d h
  have eq : Q = P := by_contra fun n => no x Q n e
  subst Q
  exact ⟨e,(t.cross m.degree tri i (fun j => e.ne (mem_singleton.mp j).symm) e).2.1⟩

#print axioms parallel_bound
#print axioms no_full_bundle
#print axioms Terminal.two_sources
end ThreeEdges.Boundary
