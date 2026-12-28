import AgreementStep

/-! Intersection theorem for three agreeing terminals, with unrestricted
multiplicities and no assumption on the original degrees of the terminals. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U : Finset V} {x y z v : V}

theorem Least.intersection (h : Least G S) (sub : R ⊂ S)
    (a : ForcedPair G R x y) (b : ForcedPair G R x z) (ne : y ≠ z)
    (lx : degIn G R x < degIn G S x) (ly : degIn G R y < degIn G S y)
    (lz : degIn G R z < degIn G S z)
    (p : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : 0 < degIn G D x) (dy : 0 < degIn G D y) (dz : 0 < degIn G D z)
    (ux : 0 < degIn G U x) (uy : 0 < degIn G U y) (uz : 0 < degIn G U z) : False := by
  have col := h.crit.colour_proper sub
  have cx := h.frame.cap _ (sub.1 a.1)
  have cy := h.frame.cap _ (sub.1 a.2.1)
  have cz := h.frame.cap _ (sub.1 b.2.1)
  have ex := p.tight o t dc uc dx dy ux uy (by omega) (by omega) a col
  have ey := p.tight t o dc uc dy dx uy ux (by omega) (by omega)
    ⟨a.2.1,a.1,a.2.2.1.symm,fun c g => (a.2.2.2 c g).symm⟩ col
  have ez := p.tight k o dc uc dz dx uz ux (by omega) (by omega)
    ⟨b.2.1,b.1,b.2.2.1.symm,fun c g => (b.2.2.2 c g).symm⟩ col
  have hx : HighAt G S x := ⟨sub.1 a.1,by omega⟩
  have hy : HighAt G S y := ⟨sub.1 a.2.1,by omega⟩
  have hz : HighAt G S z := ⟨sub.1 b.2.1,by omega⟩
  rcases singleDeletion col a b ne ex.le ey.le ez.le p o t k dc uc dx dy dz ux uy uz with s|s|s
  · exact s.impossible h sub hx hy
  · exact s.impossible h sub hy hz
  exact s.impossible h sub hz hx

theorem Fan.intersection (f : Fan G S T v) (h : Least G S)
    (mx : x ∈ mates G S T v) (my : y ∈ mates G S T v) (mz : z ∈ mates G S T v)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : Apart G (S \ T) D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : 0 < degIn G D x) (dy : 0 < degIn G D y) (dz : 0 < degIn G D z)
    (ux : 0 < degIn G U x) (uy : 0 < degIn G U y) (uz : 0 < degIn G U z) : False := by
  have loss {i} (m : i ∈ mates G S T v) : degIn G (S \ T) i < degIn G S i := by
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
    rw [union_sdiff_of_subset f.sub,f.once h m] at sum
    omega
  exact h.intersection (sdiff_ssubset f.sub (card_pos.mp (by rw [f.size]; decide)))
    (f.agree h mx my xy) (f.agree h mx mz xz) yz (loss mx) (loss my) (loss mz)
    p o t k dc uc dx dy dz ux uy uz
end BK9.V3.Agreement
