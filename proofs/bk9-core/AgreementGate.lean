import AgreementReopen

/-! Every low connection between two pinned highs meets the closed
neighborhood of each of their common neighbors. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T D U : Finset V} {x y z u : V}

omit [Fintype V] in
theorem trim (cn : ConnOn G T) (tx : 0 < degIn G T x) (ty : 0 < degIn G T y) :
    ∃ D ⊆ T, ConnOn G D ∧ degIn G D x = 1 ∧ degIn G D y = 1 := by
  classical
  let F := T.powerset.filter fun D => ConnOn G D ∧ 0 < degIn G D x ∧ 0 < degIn G D y
  obtain ⟨D,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cn,tx,ty⟩⟩)
  obtain ⟨s,c,a,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨D,sub,c,?_⟩
  by_cases sz : 1 < D.card
  · obtain ⟨i,mi,j,mj,ne,ci,cj⟩ := twoRemovable c sz
    have lose {v} (l : v ∈ D) (cv : ConnOn G (D.erase v)) :
        degIn G (D.erase v) x = 0 ∨ degIn G (D.erase v) y = 0 := by
      by_contra! no
      exact (card_erase_lt_of_mem l).not_ge (best _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset ..).trans sub),cv,Nat.pos_of_ne_zero no.1,
          Nat.pos_of_ne_zero no.2⟩))
    have once {v} (k : 0 < degIn G D v) :
        0 < degIn G (D.erase i) v ∨ 0 < degIn G (D.erase j) v := by
      obtain ⟨t,n,e⟩ := degIn_pos_iff.mp k
      by_cases eq : t = i
      · exact .inr (degIn_pos_iff.mpr ⟨t,mem_erase.mpr ⟨eq.symm ▸ ne,n⟩,e⟩)
      exact .inl (degIn_pos_iff.mpr ⟨t,mem_erase.mpr ⟨eq,n⟩,e⟩)
    have := lose mi ci
    have := lose mj cj
    have := once a
    have := once b
    have le := degIn_le_erase (G := G) D
    have := le i x
    have := le i y
    have := le j x
    have := le j y
    omega
  have cap (v) : degIn G D v ≤ D.card := card_le_card (filter_subset ..)
  have := cap x
  have := cap y
  omega

omit [Fintype V] in
theorem twoPieces (ds : D ⊆ R) (us : U ⊆ R)
    (dl : ∀ i ∈ D, degIn G R i ≤ 4) (ul : ∀ i ∈ U, degIn G R i ≤ 4)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dis : Disjoint D U) (apart : ∀ i ∈ D, ∀ j ∈ U, ¬ G.Adj i j)
    (mx : x ∈ R \ (D ∪ U)) (my : y ∈ R \ (D ∪ U)) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dx : degIn G D x = 1) (dy : degIn G D y = 1)
    (ux : degIn G U x = 1) (uy : degIn G U y = 1) :
    Bundle G R (D ∪ U) {D,U} x y := by
  have sub := union_subset ds us
  refine ⟨sub,mx,my,ne,no,?_,?_,?_,?_,?_⟩
  · simp
  · intro A m B n k
    simp only [mem_coe,mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl <;> rcases n with rfl|rfl
    · exact (k rfl).elim
    · exact dis
    · exact dis.symm
    exact (k rfl).elim
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨⟨sub,subset_union_left,dc,?_,dl⟩,⟨sub,subset_union_right,uc,?_,ul⟩⟩
    · exact fun i m j n e => (mem_union.mp n).resolve_right (fun l => apart i m j l e)
    exact fun i m j n e => (mem_union.mp n).resolve_left (fun l => apart j l i m e.symm)
  · simp [dx,ux]
  simp [dy,uy]

theorem Least.gate (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (pin : ForcedPair G R x z) (yz : y ≠ z)
    (um : u ∈ R) (xu : G.Adj x u) (yu : G.Adj y u)
    (ts : T ⊆ R) (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T) (out : z ∉ T)
    (tx : 0 < degIn G T x) (ty : 0 < degIn G T y) :
    u ∈ T ∨ ∃ i ∈ T, G.Adj i u := by
  by_contra! fail
  have no := (a.missing (h.crit.colour_proper sub)).missing
  have l : degIn G R u ≤ 4 := by
    apply (degIn_mono sub.1 _).trans
    by_contra! big
    have cap := h.frame.cap u (sub.1 um)
    exact no (h.frame.cluster hx hy ⟨sub.1 um,by omega⟩ a.2.2.1 xu yu)
  obtain ⟨D,s,c,b,k⟩ := trim cn tx ty
  have o : u ∉ D := fun m => fail.1 (s m)
  have dom {v} (hv : HighAt G S v) (m : v ∈ R) (e : G.Adj v u) : v ∈ R \ (D ∪ {u}) := by
    have d : v ∉ D := fun n => (show degIn G S v ≠ 4 by have := hv.2; omega)
      (mem_filter.mp (low (s n))).2
    simp [m,d,e.ne]
  have single {v} (e : G.Adj v u) : degIn G {u} v = 1 := by
    have eq : anchors G {u} v = {u} := by ext; simp [mem_anchors]; rintro rfl; exact e
    rw [degIn,eq,card_singleton]
  have p := twoPieces (s.trans ts) (singleton_subset_iff.mpr um)
    (fun i m => (degIn_mono sub.1 i).trans (mem_filter.mp (low (s m))).2.le)
    (by simpa using l)
    c (by intro i m j n; rw [mem_singleton.mp m,mem_singleton.mp n])
    (by simp [o]) (by simpa using (fun i m => fail.2 i (s m)))
    (dom hx a.1 xu) (dom hy a.2.1 yu) a.2.2.1 no b k (single xu) (single yu)
  have zu : z ≠ u := fun e => (pin.missing (h.crit.colour_proper sub)).missing (e.symm ▸ xu)
  have zd : z ∉ D := fun m => out (s m)
  have zm : z ∈ Common.off R (D ∪ {u}) x y := by
    simp [Common.off,pin.2.1,zu,zd,pin.2.2.1.symm,yz.symm]
  exact p.noShared h sub hx hy dx dy a zm pin rfl (fun e => o (e.symm ▸ mem_singleton_self u))
    ⟨u,mem_singleton_self u,xu.symm,yu.symm⟩
end BK9.V3.Agreement
