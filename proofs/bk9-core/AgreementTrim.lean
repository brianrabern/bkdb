import AgreementCyclePacking

/-! A distinct owner for each triple. When two triples use the same
sole position at an owner, replace them by one of two smaller requests. -/
namespace BK9.V3.Agreement.Triples
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {q : V → I} {r : I → Finset V} {A : Finset I} {i j k : I}
  {W B C : Finset V} {x y u v : V} {c : V → ℕ}

def Proper (q : V → I) (W : Finset V) (c : V → ℕ) : Prop :=
  (∀ x ∈ W, c x < 4) ∧ ∀ x ∈ W, ∀ y ∈ W, q x = q y → c x = c y → x = y

def Mixed (q : V → I) (B : Finset V) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, q x ≠ q y

def Clash (q : V → I) (B C : Finset V) : Prop :=
  ∃ t ∈ B, t ∈ C ∧ ∃ a, q t ≠ a ∧
    (∀ v ∈ B, v ≠ t → q v = a) ∧ (∀ v ∈ C, v ≠ t → q v = a) ∧
    (∀ v ∈ B, v ∈ C → v = t)

omit [DecidableEq V] [DecidableEq I] in
theorem Clash.rev (h : Clash q B C) : Clash q C B := by
  obtain ⟨t,b,d,a,e,l,s,f⟩ := h
  exact ⟨t,d,b,a,e,s,l,fun v m n => f v n m⟩

structure System (q : V → I) (W : Finset V) (A : Finset I) (r : I → Finset V) : Prop where
  sub : ∀ i ∈ A, r i ⊆ W
  size : ∀ i ∈ A, (r i).card = 3
  own : ∀ i ∈ A, ∃ x ∈ r i, q x = i
  mix : ∀ i ∈ A, Mixed q (r i)
  safe : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ Clash q (r i) (r j)

omit [DecidableEq V] [DecidableEq I] in
theorem System.restrict (p : System q W A r) {J} (s : J ⊆ A) : System q W J r :=
  ⟨fun _ m => p.sub _ (s m),fun _ m => p.size _ (s m),fun _ m => p.own _ (s m),
    fun _ m => p.mix _ (s m),fun _ m _ n => p.safe _ (s m) _ (s n)⟩

/-- Fix two positions in different cliques. A conflicting row must
belong to the other owner. Its two remaining positions rule out at
most one choice of a third position. -/
theorem trim (p : System q W A r) (base : Proper q W c)
    (s : B ⊆ W) (sz : B.card = 4) (a : x ∈ B) (b : y ∈ B) (d : q x ≠ q y) :
    ∃ z ∈ B, z ≠ x ∧ z ≠ y ∧
      ∀ j ∈ A, j ≠ q x → ¬Clash q {x,y,z} (r j) := by
  have pair : ({x,y} : Finset V) ⊆ B := insert_subset a (singleton_subset_iff.mpr b)
  have ne : x ≠ y := fun e => d (congrArg q e)
  have two : #(B \ {x,y}) = 2 := by rw [card_sdiff_of_subset pair,sz,card_pair ne]
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp two
  have opt (z) (m : z ∈ B \ {x,y}) : z ∈ B ∧ z ≠ x ∧ z ≠ y := by
    simpa using m
  obtain ⟨mu,ux,uy⟩ := opt u (by simp [eq])
  obtain ⟨mv,vx,vy⟩ := opt v (by simp [eq])
  by_contra! fail
  have aux (z) (m : z ∈ B) (zx : z ≠ x) (zy : z ≠ y) :
      q y ∈ A ∧ z ∉ r (q y) ∧
      ((q z = q x ∧ y ∈ r (q y) ∧ x ∉ r (q y) ∧ ∀ t ∈ r (q y), t ≠ y → q t = q x) ∨
       (q z = q y ∧ x ∈ r (q y) ∧ y ∉ r (q y) ∧ ∀ t ∈ r (q y), t ≠ x → q t = q y)) := by
    obtain ⟨j,hj,jx,t,mt,ht,k,tk,f,g,h⟩ := fail z m zx zy
    obtain ⟨w,n,e⟩ := p.own _ hj
    have l := f x (by simp)
    have r' := f y (by simp)
    have lz := f z (by simp)
    have wx := h x (by simp)
    have wy := h y (by simp)
    have wz := h z (by simp)
    have j' : j = q y := by have := g w n; grind
    subst j
    grind
  obtain ⟨h,nu,fu⟩ := aux u mu ux uy
  obtain ⟨_,nv,fv⟩ := aux v mv vx vy
  have impossible (w t : V) (mw : w ∈ B) (tw : t ∈ r (q y))
      (nw : w ∉ r (q y)) (uw : u ≠ w) (vw : v ≠ w)
      (qu : q u = q w) (qv : q v = q w)
      (f : ∀ z ∈ r (q y), z ≠ t → q z = q w) : False := by
    let M := insert u (insert v (insert w ((r (q y)).erase t)))
    have size : M.card = 5 := by
      simp [M,uv,uw,vw,nu,nv,nw,card_erase_of_mem tw,p.size _ h]
    have inc : M ⊆ W := insert_subset (s mu) (insert_subset (s mv)
      (insert_subset (s mw) ((erase_subset ..).trans (p.sub _ h))))
    have same (z) (l : z ∈ M) : q z = q w := by
      simp only [M,mem_insert,mem_erase] at l
      grind
    have count := card_le_card (show M.image c ⊆ range 4 from
      image_subset_iff.mpr fun _ n => mem_range.mpr (base.1 _ (inc n)))
    rw [card_image_of_injOn (show Set.InjOn c ↑M from fun i m j n =>
      base.2 _ (inc m) _ (inc n) ((same _ m).trans (same _ n).symm)),size,card_range] at count
    omega
  rcases fu with ⟨l,o,z,t⟩|⟨l,o,z,t⟩
  · exact impossible x y a o z ux vx l (fv.resolve_right (fun k => z k.2.1)).1 t
  exact impossible y x b o z uy vy l (fv.resolve_left (fun k => z k.2.1)).1 t

end BK9.V3.Agreement.Triples
