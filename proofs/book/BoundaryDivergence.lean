import BoundaryLeafMove

/-! # A singleton source reaches at least two terminal classes -/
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

def Source (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :=
  Component G (lo G S) P ∧ ∀ U, ¬StepTo G S U P

theorem Source.avoid (q : Source G S P) (n : Q ≠ P) (r : CanReach G S Q D) :
    D ≠ P ∧ Avoiding G S P Q D := by
  induction r with
  | refl => exact ⟨n,.refl⟩
  | @tail W U _ h t =>
    have k : U ≠ P := by rintro rfl; exact q.2 W h
    exact ⟨k,t.2.tail ⟨t.1,k,h⟩⟩

theorem Terminal.disjoint_or_eq {A B : Finset (Finset V)} (t : Terminal G S A)
    (s : Terminal G S B) : Disjoint A B ∨ A = B := by
  have closed {U : Finset V} {C : Finset (Finset V)} (u : Terminal G S C)
      (i : U ∈ C) (D) (r : CanReach G S U D) : D ∈ C := by
    induction r with
    | refl => exact i
    | tail _ h m => exact u.closed _ m _ h
  by_cases h : Disjoint A B
  · exact .inl h
  obtain ⟨U,i,j⟩ := not_disjoint_iff.mp h
  exact .inr (Subset.antisymm (fun _ k => closed s j _ (t.paths _ i _ k))
    (fun _ k => closed t i _ (s.paths _ j _ k)))

theorem Source.diverges (q : Source G S P) (crit : CriticalOn G S)
    (deg : ∀ v ∈ S, degIn G S v ≤ 5) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (big : (Hh).Nonempty) (pair : TwoPieces G S) :
    ∃ A B, Terminal G S A ∧ Terminal G S B ∧ Disjoint A B ∧
      (∀ U ∈ A, CanReach G S P U) ∧ ∀ U ∈ B, CanReach G S P U := by
  have silent (x) (i : x ∈ ports G Hh P) : ¬Responsive G P x ∧ degIn G P x ≤ 2 := by
    obtain ⟨U,e⟩ := pair.at_port q.1 i
    have := e.budget deg tri
    have := (mem_filter.mp e.other).2
    exact ⟨fun h => q.2 U ⟨x,e.rev,h⟩,by omega⟩
  obtain ⟨v,i,size⟩ := silent_leaf crit big q.1 silent
  have out (x) (j : x ∈ anchors G Hh v) :
      ∃ U, Passage G S U P x ∧ Responsive G U x := by
    have a : x ∈ ports G Hh P := mem_filter.mpr ⟨(mem_anchors.mp j).1,
      degIn_pos_iff.mpr ⟨v,i,(mem_anchors.mp j).2.symm⟩⟩
    obtain ⟨U,e⟩ := pair.at_port q.1 a
    exact ⟨U,e.rev,(e.asymmetric deg tri (silent _ a).1).2.2⟩
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < (anchors G Hh v).card from (show 0 < degIn G Hh v by omega))
  obtain ⟨U,e,a⟩ := out x j
  obtain ⟨A,t,l⟩ := terminal_class e.left
  obtain ⟨D,k⟩ := t.some
  have r : CanReach G S P U := .single ⟨x,e.rev,a⟩
  by_contra no
  apply leaf_diverges crit deg tri q.1 (t.members _ k) (q.avoid e.ne (l _ k)).1 i size
  intro y m
  obtain ⟨W,f,b⟩ := out y m
  obtain ⟨B,s,h⟩ := terminal_class f.left
  rcases t.disjoint_or_eq s with z|z
  · have w : CanReach G S P W := .single ⟨y,f.rev,b⟩
    exact (no ⟨A,B,t,s,z,fun _ g => r.trans (l _ g),fun _ g => w.trans (h _ g)⟩).elim
  subst B
  exact ⟨W,f,b,(q.avoid f.ne (h _ k)).2⟩

/-- Even a local leaf of the simple graph on low components forces a split. -/
theorem no_leaf (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (big : 3 ≤ (Hh).card) (d : Component G Ll D)
    (all : ∀ x ∈ ports G Hh D, Passage G S D P x) : False := by
  have pos := card_pos.mp (show 0 < (Hh).card by omega)
  have count := Slots.many_ports m big d
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (ports G Hh D).card by omega)
  have e := all x i
  have two := fun v h => (tri v h).le
  have free (v) (h : v ∈ ports G Hh D) : FreeAt G (S \ (D ∪ P)) v := by
    rw [← sdiff_sdiff]
    exact (all _ h).free two
  have exit (n : ∀ x ∈ ports G Hh D, ¬Responsive G D x) : False := by
    obtain ⟨v,j,h⟩ := silent_leaf m.crit pos d (fun y a => by
      have := (all y a).budget m.degree tri
      have := (mem_filter.mp (all y a).other).2
      exact ⟨n y a,by omega⟩)
    apply leaf_diverges m.crit m.degree tri d e.right e.ne.symm j h
    intro y k
    have l : y ∈ ports G Hh D := mem_filter.mpr ⟨(mem_anchors.mp k).1,
      degIn_pos_iff.mpr ⟨v,j,(mem_anchors.mp k).2.symm⟩⟩
    exact ⟨P,(all y l).rev,((all y l).asymmetric m.degree tri (n y l)).2.2,.refl⟩
  rcases (component_cover m.crit d e.right e.ne).dichotomy with z|z|⟨eq,h,_⟩
  · exact exit fun v j r => notMem_empty v (z ▸ (mem_ends.mpr ⟨free _ j,r⟩ :
      v ∈ responsiveEnds G (S \ (D ∪ P)) D))
  · apply no_full_bundle (P := P) m tri d pos
    intro v j
    have n : ¬Responsive G P v := fun r => notMem_empty v (z ▸ (mem_ends.mpr ⟨free _ j,r⟩ :
      v ∈ responsiveEnds G (S \ (D ∪ P)) P))
    exact ⟨all v j,((all v j).rev.asymmetric m.degree tri n).2.1⟩
  have sub : ports G Hh D ⊆ responsiveEnds G (S \ (D ∪ P)) D := by
    intro v j
    by_cases r : Responsive G D v
    · exact mem_ends.mpr ⟨free _ j,r⟩
    rw [eq]
    exact mem_ends.mpr ⟨free _ j,((all v j).asymmetric m.degree tri r).2.2⟩
  exact absurd ((count.trans (card_le_card sub)).trans h) (by decide)

theorem leaf_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (d : Component G Ll D) (all : ∀ x ∈ ports G Hh D, Passage G S D P x) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have t : ¬NoPair G S := fun h => no_leaf ⟨crit,deg,cl,h⟩ tri big d all
  unfold NoPair at t
  push Not at t
  obtain ⟨x,i,y,j,n,g⟩ := t
  exact ⟨x,i,y,j,n,g,crit.ore_split i j n g⟩

#print axioms Source.diverges
#print axioms leaf_ore
end ThreeEdges.Boundary
