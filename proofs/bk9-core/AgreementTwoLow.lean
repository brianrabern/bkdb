import AgreementBypass

/-! With just two low components both must meet the terminal clique,
while the terminal itself has neighbors in exactly one. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R D U : Finset V} {x y z : V}

def AtClique (G : SimpleGraph V) [DecidableRel G.Adj] (S R D : Finset V) (x : V) :=
  ∃ u ∈ R, HighAt G S u ∧ Near G x u ∧ 0 < degIn G D u

theorem MinimalPins.twoLow (p : MinimalPins G S R) (h : Least G S)
    (hx : HighAt G S x) (hy : HighAt G S y) (hz : HighAt G S z)
    (a : ForcedPair G R x y) (b : ForcedPair G R x z) (yz : y ≠ z)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) (dz : degIn G R z ≤ 4)
    (cov : ∀ i, i ∈ R ∧ i ∈ lowPart G 4 S ↔ i ∈ D ∨ i ∈ U)
    (cd : ConnOn G D) (cu : ConnOn G U) :
    AtClique G S R D x ∧ AtClique G S R U x ∧
    ((0 < degIn G D x ∧ degIn G U x = 0) ∨ (0 < degIn G U x ∧ degIn G D x = 0)) := by
  have loss {w} (k : HighAt G S w) (l : degIn G R w ≤ 4) : degIn G R w < degIn G S w :=
    by rw [k.2]; omega
  have no {w} (k : HighAt G S w) (m : w ∈ D ∨ w ∈ U) : False := by
    have := (mem_filter.mp ((cov w).mpr m).2).2
    have := k.2
    omega
  have lo {i} (m : i ∈ D ∨ i ∈ U) : degIn G R i ≤ 4 :=
    (degIn_mono p.1.1 i).trans (mem_filter.mp ((cov i).mpr m).2).2.le
  have reach {A B : Finset V} (cn : ConnOn G A) (incl : ∀ i ∈ A, i ∈ D ∨ i ∈ U)
      (rest : ∀ i, i ∈ D ∨ i ∈ U → i ∉ A → i ∈ B) : AtClique G S R B x := by
    have xo : x ∉ A := fun m => no hx (incl _ m)
    have path := p.detour h a (loss hx dx) (loss hy dy)
      (fun i m => ((cov i).mpr (incl i m)).1) cn xo (fun m => no hy (incl _ m))
      (fun _ m => lo (incl _ m))
    obtain ⟨i,m,g,u,n,k,e,r⟩ := leaveClique h.frame hx (mem_sdiff.mpr ⟨a.1,xo⟩) path
      a.2.2.1 (a.missing (h.crit.colour_proper p.1)).missing
    obtain ⟨ir,o⟩ := mem_sdiff.mp m
    have s := p.1.1 ir
    have : degIn G S i ≠ 5 := fun d => g ⟨s,d⟩
    have := h.crit.min_degree s
    have := h.frame.cap i s
    have im := (cov i).mp ⟨ir,mem_filter.mpr ⟨s,by omega⟩⟩
    exact ⟨u,(mem_sdiff.mp n).1,k,e,degIn_pos_iff.mpr ⟨i,rest _ im o,r⟩⟩
  refine ⟨reach cu (fun _ m => .inr m) (fun _ m o => m.resolve_right o),
    reach cd (fun _ m => .inl m) (fun _ m o => m.resolve_left o),?_⟩
  have some : 0 < degIn G D x ∨ 0 < degIn G U x := by
    by_contra! none
    have four : degIn G R x = 4 := by
      by_contra ne
      exact h.non (forced_ore h.crit h.frame h.ih p.1 hx hy (by omega) dy a)
    let L := anchors G R x
    have high {i} (m : i ∈ L) : HighAt G S i := by
      obtain ⟨n,e⟩ := mem_anchors.mp m
      have s := p.1.1 n
      by_contra bad
      have : degIn G S i ≠ 5 := fun d => bad ⟨s,d⟩
      have := h.crit.min_degree s
      have := h.frame.cap i s
      rcases (cov i).mp ⟨n,mem_filter.mpr ⟨s,by omega⟩⟩ with u|u
      · exact none.1.not_gt (degIn_pos_iff.mpr ⟨i,u,e⟩)
      exact none.2.not_gt (degIn_pos_iff.mpr ⟨i,u,e⟩)
    have cl : CliqueOn G L := fun _ m _ n d => h.frame.cluster (high m) (high n) hx d
      (mem_anchors.mp m).2.symm (mem_anchors.mp n).2.symm
    exact h.noFive (insert_subset hx.1 (fun _ m => (high m).1))
      (by rw [card_insert_of_notMem (show x ∉ L from fun m => (mem_anchors.mp m).2.ne rfl),
        show L.card = 4 from four]) (extend_clique cl (fun _ m => (mem_anchors.mp m).2))
  have pair : ForcedPair G R y z :=
    ⟨a.2.1,b.2.1,yz,fun _ g => (a.2.2.2 _ g).symm.trans (b.2.2.2 _ g)⟩
  obtain ⟨i,m,l,_⟩ := p.bypass h pair hy (loss hy dy) (loss hz dz) a.1 a.2.2.1 b.2.2.1 dx
  have avoid {A : Finset V} (cn : ConnOn G A) (incl : ∀ j ∈ A, j ∈ D ∨ j ∈ U)
      (im : i ∈ A) : degIn G A x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro k
    obtain ⟨j,n,e⟩ := degIn_pos_iff.mp k
    have sub : A ⊆ (R.filter fun w => degIn G R w ≤ 4) \ {y,z} := by
      intro w g
      have t := incl _ g
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨((cov w).mpr t).1,lo t⟩,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact no hy t
      exact no hz t
    exact (mem_sdiff.mp m).2 (inRegion.mpr
      ((.single ⟨e,sub n⟩ : Reach G _ x j).trans (Reach.mono (cn _ n _ im) sub)))
  rcases (cov i).mp ⟨(mem_sdiff.mp m).1,l⟩ with v|v
  · have zero := avoid cd (fun _ m => .inl m) v
    exact .inr ⟨some.resolve_left (by omega),zero⟩
  have zero := avoid cu (fun _ m => .inr m) v
  exact .inl ⟨some.resolve_right (by omega),zero⟩
end BK9.V3.Agreement
