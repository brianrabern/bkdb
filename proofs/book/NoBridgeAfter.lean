import NineSix

/-! # Two crossing edges remain after any one deletion -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {p q : V}

/-- Each shore needs four edges in the critical graph. The deleted
vertex can have paid for at most five of the eight. -/
theorem two_crossings (h : CriticalOn J W) (cap : degIn J W w ≤ 5)
    (cov : W.erase w = A ∪ B) (apart : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    2 ≤ crossing J A B := by
  by_cases ww : w ∈ W
  case neg =>
    rw [erase_eq_of_notMem ww] at cov
    exact le_trans (by decide) (h.cut_lower cov apart ha hb)
  have split {A B : Finset V} (e : W.erase w = A ∪ B) (dis : Disjoint A B)
      (n : A.Nonempty) : 4 ≤ degIn J A w + crossing J A B := by
    have out : w ∉ A ∪ B := e ▸ notMem_erase w W
    have all : W = A ∪ insert w B := by rw [union_insert,← e,insert_erase ww]
    have far : Disjoint A (insert w B) := disjoint_insert_right.mpr
      ⟨fun k => out (mem_union_left _ k),dis⟩
    have cut := h.cut_lower all far n (insert_nonempty ..)
    rwa [crossing,sum_insert (show w ∉ B from fun k => out (mem_union_right _ k))] at cut
  have a := split cov apart ha
  have b := split (cov.trans (union_comm ..)) apart.symm hb
  rw [crossing_comm] at b
  have le := (degIn_mono (G := J) (erase_subset w W) w).trans cap
  rw [cov,degIn_union apart] at le
  omega

/-- Any region attached by at most one edge lies wholly on one side
of the surviving witness. -/
theorem cannot_split (h : CriticalOn J W) (cap : degIn J W w ≤ 5)
    (only : ∀ u ∈ W.erase w, u ∈ C → ∀ v ∈ W.erase w, v ∉ C →
      J.Adj u v → u = p ∧ v = q) (hit : x ∈ W.erase w) (xc : x ∈ C)
    (far : y ∈ W.erase w) (yc : y ∉ C) : False := by
  let R := W.erase w
  have cut := two_crossings h cap (A := R ∩ C) (B := R \ C)
    (by ext; simp [R]; tauto) (Finset.disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp b).2 (mem_inter.mp a).2) ⟨x,mem_inter.mpr ⟨hit,xc⟩⟩ ⟨y,mem_sdiff.mpr ⟨far,yc⟩⟩
  have sub : cutEdges J (R ∩ C) (R \ C) ⊆ {(p,q)} := by
    rintro ⟨u,v⟩ i
    obtain ⟨hu,hv,e⟩ := mem_cutEdges.mp i
    exact mem_singleton.mpr (Prod.mk.injEq .. |>.mpr
      (only u (mem_inter.mp hu).1 (mem_inter.mp hu).2 v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2 e))
  have le := card_le_card sub
  rw [card_cutEdges,card_singleton] at le
  omega

omit [DecidableRel G.Adj] in
theorem enclosed (only : ∀ u ∈ W, ∀ v ∈ X, G.Adj u v →
      v ∉ W → ∃ C ∈ counted G (X.erase u), v ∈ C ∧ Disjoint C W ∧
        ∀ z ∈ C, G.Adj u z → z = v)
    (h : CriticalOn F U) (cap : degIn F U w ≤ 5) (edges : F ≤ G)
    (sub : U.erase w ⊆ X) (hit : ¬ Disjoint W (U.erase w)) : U.erase w ⊆ W := by
  obtain ⟨p,pw,pu⟩ := not_disjoint_iff.mp hit
  have conn : ConnOn F (U.erase w) := by
    by_cases wu : w ∈ U
    · exact h.two_connected.2 w wu
    rw [erase_eq_of_notMem wu]
    exact h.connected
  intro a ha
  have path := conn p pu a ha
  clear ha
  induction path with
  | refl => exact pw
  | @tail u v _ e ih =>
    by_contra out
    obtain ⟨C,hc,vc,dis,k⟩ := only u ih v (sub e.2) (edges e.1) out
    apply cannot_split (p := v) (q := u) h cap _ e.2 vc pu (Finset.disjoint_right.mp dis pw)
    intro z _ zc t ht nt zt
    have tu : t = u := by_contra fun ne => nt ((mem_counted.mp hc).2.2 z zc t
      (mem_erase.mpr ⟨ne,sub ht⟩) (edges zt))
    exact ⟨k _ zc (tu ▸ (edges zt).symm),tu⟩

#print axioms two_crossings
end ThreeEdges.Support.Policy
