import BoundaryParity

/-! # Each end needs at least two incoming singles -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

open ThreeEdges.Cut
variable {A : Finset (Finset V)}

noncomputable def entry (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (A : Finset (Finset V)) (D : Finset V) :=
  ports G (hi G S) D \ endsIn G S A D

theorem Terminal.outside (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S) (i : D ∈ A)
    (j : x ∈ entry G S A D) :
    ∃ P, P ∉ A ∧ Passage G S D P x ∧ OddBridge G P x ∧ degIn G D x = 1 := by
  obtain ⟨h,k⟩ := mem_sdiff.mp j
  obtain ⟨P,e⟩ := pair.at_port (t.members _ i) h
  have n : P ∉ A := fun a => k (t.internal m tri i a e)
  have r := t.cross m.degree tri i n e
  exact ⟨P,n,e,r.1,r.2.1⟩

theorem Terminal.two_entries (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (big : 3 ≤ (Hh).card) (i : D ∈ A)
    (h : ∀ x ∈ endsIn G S A D, ∀ y ∈ endsIn G S A D, Back G S D x y) :
    2 ≤ (entry G S A D).card := by
  have d := t.members _ i
  have b : Base G S D := ⟨m.crit,d.sub,d.nonempty,fun _ j => (tri _ j).le⟩
  have le := (few_internal m.crit b.two d h).1
  have sub : endsIn G S A D ⊆ ports G Hh D := by
    intro x j
    obtain ⟨_,_,_,a⟩ := mem_filter.mp j
    exact a.port
  have l := Slots.many_ports m big d
  have k := card_sdiff_add_card_eq_card sub
  unfold entry
  by_contra! small
  obtain ⟨z,eq⟩ := card_eq_one.mp
    (show (ports G Hh D \ endsIn G S A D).card = 1 by omega)
  obtain ⟨x,y,n,f⟩ := card_eq_two.mp (show (endsIn G S A D).card = 2 by omega)
  have a : z ∈ entry G S A D := by unfold entry; rw [eq]; simp
  obtain ⟨_,_,_,_,one⟩ := t.outside m tri pair i a
  obtain ⟨v,p⟩ := card_eq_one.mp (show (anchors G D z).card = 1 from one)
  have r : v ∈ D := (mem_anchors.mp (by rw [p]; simp : v ∈ anchors G D z)).1
  obtain ⟨w,g,u,_⟩ := rooted d.conn d.nonempty _ r
  have j : x ∈ endsIn G S A D := by rw [f]; simp
  have o : y ∈ endsIn G S A D := by rw [f]; simp
  have s := even_pair b d j o n (h _ j _ o) (h _ o _ j) g
  have total := even_total b d g
  rw [← sum_sdiff sub,eq,sum_singleton,one_weight p,u,f,
    sum_insert (by simp [n]),sum_singleton] at total
  rcases s with s|s <;> omega

theorem Terminal.far (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (big : 3 ≤ (Hh).card) (i : D ∈ A) (j : P ∈ A) (n : D ≠ P) :
    ∃ U ∈ A, U ≠ D ∧ 2 ≤ (entry G S A U).card := by
  obtain ⟨W,l,_,e⟩ := t.next m tri i j n
  obtain ⟨U,u,k,_,b⟩ := far_end (fun v a => (tri v a).le) i l e
  exact ⟨U,u,k,t.two_entries m tri pair big u b⟩

end ThreeEdges.Boundary
