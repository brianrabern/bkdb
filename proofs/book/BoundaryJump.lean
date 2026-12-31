import BoundaryDouble

/-! # Crossing the cut by an edge of the original graph -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection

theorem jump (all : ∀ A ∈ B, Component G Ll A)
    (two : ∀ t ∈ Hh, degIn G Hh t ≤ 2)
    (p : FourOn G (outside S B) c) (law : LocalLaw G S B w)
    (inside : Inside G S B x) (e : Link G S U W v)
    (i : U ∉ B) (j : W ∉ B) (edge : G.Adj x v) (active : w v ≠ 0)
    (ny : w y ≠ 0) (diff : v ≠ y) (apart : ¬G.Adj v y)
    (off : ∀ t ∈ U ∪ W, ¬G.Adj t y) :
    ∃ f, LocalLaw G S (insert U (insert W B)) f ∧ f y ≠ 0 := by
  let R := outside S B
  let E := insert U (insert W B)
  let F := outside S E
  have sub : B ⊆ E := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  have eq : F = R \ (U ∪ W) := by
    ext t
    simp only [F,R,E,out_iff,mem_sdiff,mem_union,mem_insert]
    grind
  have hy : y ≠ x := by
    rintro rfl
    exact ny (inside.zero all two law.1 p)
  obtain ⟨A,a,D,d,g⟩ := inside
  have high (t) (m : t ∈ Hh) : t ∈ R :=
    out_iff.mpr ⟨(mem_sdiff.mp m).1,fun _ b l => (mem_sdiff.mp m).2 ((all _ b).sub l)⟩
  have hx := (mem_filter.mp g.port).1
  have hv := (mem_filter.mp e.port).1
  have small : degIn G R x ≤ 2 := by
    have k : R ⊆ (S \ A) \ D := fun t m =>
      let l := out_iff.mp m
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨l.1,l.2 _ a⟩,l.2 _ d⟩
    exact (degIn_mono k x).trans (g.free two).2
  have h := omit_free law.1.1 p (high _ hx) small
  have zero (t) (m : t ∈ U ∪ W) : w t = 0 := by
    rcases mem_union.mp m with l|l
    · exact law.1.2 _ (e.left.sub l) (still e.left all i l)
    exact law.1.2 _ (e.right.sub l) (still e.right all j l)
  have red : (R.erase x) \ (U ∪ W) = F.erase x := by
    rw [eq]
    ext t
    simp only [mem_erase,mem_sdiff]
    tauto
  have inc (t) (m : t ∈ Hh) : t ∈ F := by
    rw [eq]
    exact mem_sdiff.mpr ⟨high _ m,fun b => (mem_sdiff.mp m).2
      ((mem_union.mp b).elim (fun k => e.left.sub k) (fun k => e.right.sub k))⟩
  have bound : degIn G (F.erase x) v ≤ 1 := by
    have k : F ⊆ (S \ U) \ W := by
      rw [eq]
      intro t m
      obtain ⟨l,n⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(out_iff.mp l).1,fun b => n (mem_union_left W b)⟩,
        fun b => n (mem_union_right U b)⟩
    have := (degIn_mono k v).trans ((passage e).free two).2
    have := degIn_erase_lt (inc _ hx) edge.symm
    omega
  obtain ⟨u,bu,nu⟩ := e.first
  obtain ⟨z,bz,nz⟩ := e.second
  have iv : v ∈ (R.erase x) \ (U ∪ W) := red.symm ▸ mem_erase.mpr ⟨edge.ne.symm,inc _ hv⟩
  have s : R.erase x ⊆ S := (erase_subset ..).trans sdiff_subset
  have step := double e s h zero bu bz (smaller p (erase_subset ..)) iv
    (by rw [red]; exact bound) active nu nz
  rw [red] at step
  let f := fun t => if t = x then 0 else if t = v then 0 else
    triple G v w (weight G U u) (weight G W z) t
  have l : Conserved G F f := lift (lift step)
  have calc' (t) (k : ∀ r ∈ U ∪ W, ¬G.Adj r t) (n : ¬G.Adj v t) :
      triple G v w (weight G U u) (weight G W z) t =
        weight G W z v * (weight G U u v * w t) := by
    have left : weight G U u t = 0 := sum_eq_zero fun _ m => ite_eq_right (k _ (mem_union_left W m))
    have r : weight G W z t = 0 := sum_eq_zero fun _ m => ite_eq_right (k _ (mem_union_right U m))
    simp [triple,combine,left,r,n]
  have gone (t) (m : w t = 0) (k : ∀ r ∈ U ∪ W, ¬G.Adj r t) (n : ¬G.Adj v t) :
      f t = 0 := by simp [f,calc' _ k n,m]
  refine ⟨f,⟨⟨l,?_⟩,?_⟩,?_⟩
  · intro t m k
    change t ∈ F at k
    rw [eq] at k
    obtain ⟨o,b⟩ := mem_sdiff.mp k
    apply gone t (law.1.2 _ m o) _ (fun adj => b (mem_union.mpr (e.cover _ m adj)))
    intro r h adj
    rcases mem_union.mp h with g|g
    · exact b (mem_union_left W (e.left.closed _ g _ m adj))
    exact b (mem_union_right U (e.right.closed _ g _ m adj))
  · intro t m
    by_cases n : w t = 0
    · by_cases r : G.Adj v t
      · exact .inr ⟨v,⟨U,mem_insert_self ..,W,mem_insert_of_mem (mem_insert_self ..),passage e⟩,r⟩
      left
      by_contra! no
      apply m (gone _ n _ r)
      intro b k
      rcases mem_union.mp k with g|g
      · exact no U (mem_insert_self ..) b g
      exact no W (mem_insert_of_mem (mem_insert_self ..)) b g
    rcases law.2 t n with ⟨Q,o,b⟩|⟨q,⟨I,o,J,k,r⟩,adj⟩
    · exact .inl ⟨Q,sub o,b⟩
    exact .inr ⟨q,⟨I,sub o,J,sub k,r⟩,adj⟩
  simp [f,hy,diff.symm,calc' y off apart,ny,nu,nz]

#print axioms jump
end ReturnTree
end ThreeEdges.Boundary
