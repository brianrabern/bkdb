import Reverse.Ledger

/-! Reachability from one reference state. The order used below is the
least number of steps to an entrance. No covering walk is necessary. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Step (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) (y z : V) : Prop where
  target : Ready G c
  agree : Align G b c
  fromH : y ∈ removable G b.H 3
  toH : z ∈ removable G c.H 3
  same : b.H.erase y = c.H.erase z
  kind : Member G b.X y ↔ Member G c.X z

inductive Walk (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) :
    ℕ → Board V → Prop
  | start (r : Ready G a) : Walk G a 0 a
  | next {n b c y z} (w : Walk G a n b) (s : Step G b c y z) : Walk G a (n+1) c

def Reaches (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) :=
  ∃ i, Walk G a i b

theorem Walk.ready (w : Walk G a i b) : Ready G b := by
  cases w with
  | start r => exact r
  | next _ s => exact s.target

theorem Walk.agree (w : Walk G a i b) : Align G a b := by
  induction w with
  | start => exact Align.refl ..
  | next _ s ih => exact ih.trans s.agree

theorem Reaches.agree (w : Reaches G a b) : Align G a b := w.choose_spec.agree
theorem Reaches.ready (w : Reaches G a b) : Ready G b := w.choose_spec.ready
theorem Reaches.step (w : Reaches G a b) (s : Step G b c y z) : Reaches G a c :=
  ⟨_,Walk.next w.choose_spec s⟩

theorem Step.old (s : Step G b c y z) (h : x ∈ b.H) (n : x ≠ y) : x ∈ c.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [s.same] at u
  exact (mem_erase.mp u).2

theorem Step.new (s : Step G b c y z) (h : x ∈ c.H) (n : x ≠ z) : x ∈ b.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [← s.same] at u
  exact (mem_erase.mp u).2

omit [DecidableRel G.Adj] in
theorem dual (h : y ∈ J) : (J.erase y)ᶜ.erase y = Jᶜ := by
  ext v
  simp only [mem_erase,mem_compl]
  grind

omit [DecidableRel G.Adj] in
theorem Board.outside (m : y ∈ removable G b.H 3) :
    (insert y b.D).erase y = b.D :=
  erase_insert (mem_compl.mp (mem_removable.mp m).1)

omit [DecidableRel G.Adj] in
theorem Board.opened (m : y ∈ removable G b.H 3) :
    b.H.erase y = (insert y b.D)ᶜ := by
  rw [← dual (mem_insert_self y b.D),Board.outside m]
  rfl

theorem Ready.repoint (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y ∨ Touch G b.X y) :
    Step G b ⟨b.D,b.X,y⟩ y y := by
  obtain ⟨n,k⟩ := r.change g f m h
  exact ⟨n,k,m,m,rfl,Iff.rfl⟩

theorem Ready.marked (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y) :
    ∃ Q E, Fixed G Q b.X ∧ E ⊆ Q ∧ y ∈ E ∧ 2 ≤ E.card ∧
      ∀ z ∈ E, ∃ c, Step G b c y z := by
  obtain ⟨r',k⟩ := r.change g f m (.inl h)
  let J := insert y b.D
  have sy : J.erase y = b.D := Board.outside m
  have hy : y ∈ J := mem_insert_self ..
  have v : y ∈ removable G (J.erase y)ᶜ 3 := by rw [sy]; exact m
  have s := r.focus.stable
  have t : Stable G (J.erase y) b.X := by rw [sy]; exact s
  obtain ⟨Q,E,Z,u⟩ := h.detect s g f m
  have ov := g.overlap f
  obtain ⟨iy,l,_,o⟩ := u.release t g f v
  refine ⟨Q,E ∩ core G Q,u.fixed t ov f,inter_subset_left.trans u.sub,iy,l,fun z hz => ?_⟩
  let Y := insert (Q.erase z) Z
  let c : Board V := ⟨J.erase z,Y,z⟩
  have zq := u.sub (mem_inter.mp hz).1
  have zj := u.whole.sub zq
  have no := new_rem v hy zj
  have e : SameGroups G b.X Y := u.same t ov f (mem_inter.mp hz).2
  have mem : Member G Y z := ⟨Q,(e _).mp (u.fixed t ov f),zq⟩
  have ok : Valid G c := mem.focus (o z hz) no
  have ueq : b.H.erase y = c.H.erase z :=
    (Board.opened m).trans (dual zj).symm
  have e' : tags G b.X (b.H.erase y) = tags G c.X c.U := by
    change _ = tags G Y (c.H.erase z)
    rw [ueq]
    ext T
    rw [mem_tags,mem_tags]
    exact ⟨fun t => t.groups e,fun t => t.groups (fun Q => (e Q).symm)⟩
  obtain ⟨w,al⟩ := r'.transfer ok e e'
  exact ⟨c,w,k.trans al,m,no,ueq,iff_of_true h mem⟩

end BK9.Reverse
