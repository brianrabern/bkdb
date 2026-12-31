import LowComponents
import PairDegrees

/-! # A connected low separator after deleting a single vertex -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {J : SimpleGraph V}
  {B D E T R : Finset V} {x z : V}

/-- A connected set can replace the entire outside of a region if it
retains all the boundary neighbours of that region. -/
theorem localize (c : ConnOn J R) (sub : B ⊆ R) (es : E ⊆ R)
    (ne : E.Nonempty) (ec : ConnOn J E)
    (all : ∀ a ∈ B, ∀ b ∈ R, J.Adj a b → b ∈ B ∪ E) : ConnOn J (B ∪ E) := by
  obtain ⟨r,hr⟩ := ne
  apply connOn_of_root (mem_union_right B hr)
  intro y hy
  by_contra no
  obtain ⟨A,p,h⟩ := component_exists J hy
  have dis (a) (ha : a ∈ A) : a ∉ E := by
    intro k
    exact no ((Reach.mono (ec r hr a k) subset_union_right).trans (Reach.mono (p.conn a ha y h) p.sub))
  obtain ⟨a,ha,b,hb,n,e⟩ := exists_crossing c (p.sub.trans (union_subset sub es))
    p.nonempty (es hr) (fun l => dis r l hr)
  exact n (p.closed a ha b (all a ((mem_union.mp (p.sub ha)).resolve_right (dis a ha)) b hb e) e)

/-- Trim the connected set D to a minimal connected set containing
all the neighbours of B in D. No vertex of the trimmed set cuts the union. -/
theorem trim (p : Component J (R \ D) B) (ne : D.Nonempty)
    (dc : ConnOn J D) :
    ∃ E ⊆ D, E.Nonempty ∧ ConnOn J E ∧
      (∀ a ∈ B, ∀ b ∈ R, J.Adj a b → b ∈ B ∪ E) ∧
      ∀ v ∈ E, ConnOn J ((B ∪ E).erase v) := by
  classical
  let good (A : Finset V) := A.Nonempty ∧ ConnOn J A ∧
    ∀ a ∈ B, ∀ b ∈ R, J.Adj a b → b ∈ B ∪ A
  have init : good D := by
    refine ⟨ne,dc,fun a h b k e => ?_⟩
    by_cases i : b ∈ D
    · exact mem_union_right _ i
    exact mem_union_left _ (p.closed _ h _ (mem_sdiff.mpr ⟨k,i⟩) e)
  obtain ⟨E,m,min⟩ := exists_min_image (D.powerset.filter good) card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,init⟩⟩
  obtain ⟨ed,en,ec,all⟩ := mem_filter.mp m
  have sub := mem_powerset.mp ed
  refine ⟨E,sub,en,ec,all,fun v hv => ?_⟩
  let L := (B ∪ E).erase v
  have bs : B ⊆ L := fun a i => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp (p.sub i)).2 (e.symm ▸ sub hv),mem_union_left _ i⟩
  obtain ⟨r,hr⟩ := p.nonempty
  apply connOn_of_root (bs hr)
  intro y hy
  by_contra no
  obtain ⟨A,h,ya⟩ := component_exists J hy
  have off (a) (i : a ∈ B) : a ∉ A := fun k =>
    no ((Reach.mono (p.conn _ hr a i) bs).trans (Reach.mono (h.conn _ k _ ya) h.sub))
  have out : v ∉ A := fun k => (mem_erase.mp (h.sub k)).1 rfl
  have ae : A ⊆ E := fun a k =>
    (mem_union.mp (mem_of_mem_erase (h.sub k))).resolve_left fun i => off a i k
  have ve := mem_sdiff.mpr ⟨hv,out⟩
  have small : good (E \ A) := by
    refine ⟨⟨v,ve⟩,connOn_of_root ve ?_,fun a i b k e => ?_⟩
    · intro t j
      have walk (a) (q : Reach J E v a) (o : a ∉ A) : Reach J (E \ A) v a := by
        induction q with
        | refl => exact .refl
        | @tail u w l e ih =>
          by_cases eq : w = v
          · subst w; exact .refl
          exact (ih fun uA => o (h.closed _ uA _
            (mem_erase.mpr ⟨eq,mem_union_right _ e.2⟩) e.1)).tail
              ⟨e.1,mem_sdiff.mpr ⟨e.2,o⟩⟩
      exact walk _ (ec _ hv t (mem_sdiff.mp j).1) (mem_sdiff.mp j).2
    rcases mem_union.mp (all a i b k e) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_sdiff.mpr ⟨l,fun bA => off a i (h.closed _ bA _ (bs i) e.symm)⟩)
  exact (card_lt_card (show E \ A ⊂ E from ⟨sdiff_subset,fun le =>
    (mem_sdiff.mp (le (ae ya))).2 ya⟩)).not_ge
      (min _ (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub),small⟩))

variable [DecidableRel J.Adj]

/-- In a 5-critical graph of maximum degree at most five, remove x
and a connected nonempty set D of lows. Every remaining all-low
component lies in a clique with a vertex of D. -/
theorem clique (crit : CriticalOn J T) (xt : x ∈ T) (cx : degIn J T x ≤ 5)
    (ds : D ⊆ T.erase x) (ne : D.Nonempty) (dc : ConnOn J D)
    (ld : D ⊆ lowPart J 4 T) (p : Component J (T.erase x \ D) B)
    (lb : B ⊆ lowPart J 4 T) :
    ∃ E ⊆ D, E.Nonempty ∧ CliqueOn J (B ∪ E) ∧
      ∀ a ∈ B, ∀ b ∈ T.erase x, J.Adj a b → b ∈ B ∪ E := by
  obtain ⟨E,ed,en,ec,all,k⟩ := trim p ne dc
  have bs := p.sub.trans sdiff_subset
  have es := ed.trans ds
  have two : TwoConnOn J (B ∪ E) := by
    refine ⟨localize (crit.two_connected.2 _ xt) bs es en ec all,fun v i => ?_⟩
    rcases mem_union.mp i with h|h
    · have out : v ∉ E := fun a => (mem_sdiff.mp (p.sub h)).2 (ed a)
      have l := mem_filter.mp (lb h)
      have c : ConnOn J ((T.erase x).erase v) := by
        by_contra no
        have := (crit.separator_high xt l.1 (mem_erase.mp (bs h)).1.symm no cx
          (by rw [l.2]; decide)).2.2
        omega
      rw [show (B ∪ E).erase v = B.erase v ∪ E by ext; simp; grind]
      apply localize c (erase_subset_erase _ bs)
        (fun a j => mem_erase.mpr ⟨fun e => out (e ▸ j),es j⟩) en ec
      intro a j b l e
      rcases mem_union.mp (all _ (mem_of_mem_erase j) b (mem_of_mem_erase l) e) with t|t
      · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp l).1,t⟩)
      exact mem_union_right _ t
    exact k v h
  refine ⟨E,ed,en,?_,all⟩
  rcases crit.low_gallai _ (union_subset lb (ed.trans ld)) two with cl|odd
  · exact cl
  obtain ⟨a,h⟩ := p.nonempty
  have atMost := odd.2.2.2 a (mem_union_left E h)
  have inc : anchors J T a ⊆ insert x (anchors J (B ∪ E) a) := by
    intro y u
    obtain ⟨yt,e⟩ := mem_anchors.mp u
    by_cases r : y = x
    · exact mem_insert.mpr (.inl r)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨all _ h y (mem_erase.mpr ⟨r,yt⟩) e,e⟩)
  have lo := (mem_filter.mp (lb h)).2
  have cost := (card_le_card inc).trans (card_insert_le ..)
  unfold degIn at lo atMost
  omega

#print axioms clique
end ThreeEdges.LowShore
