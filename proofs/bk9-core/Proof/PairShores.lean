import AlignColour
import OreComposition

/-! # The two shores of a separating pair, without a degree bound -/

namespace BK9.V3
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S L R : Finset V} {x y : V}

/-- Shores without the two vertices in the separator. -/
structure PairShores (G : SimpleGraph V) (S L R : Finset V) (x y : V) : Prop where
  support : S = insert x (insert y (L ∪ R))
  xout : x ∉ L ∪ R
  yout : y ∉ L ∪ R
  ne : x ≠ y
  dis : Disjoint L R
  left : L.Nonempty
  right : R.Nonempty
  apart : ∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v

theorem pairShores_of_not_conn (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (sep : ¬ ConnOn G ((S.erase x).erase y)) : ∃ L R, PairShores G S L R x y := by
  classical
  let T := (S.erase x).erase y
  unfold ConnOn at sep
  push Not at sep
  obtain ⟨a, ha, b, hb, no⟩ := sep
  let L := T.filter (Reach G T a)
  have sub : L ⊆ T := filter_subset ..
  have cov := union_sdiff_of_subset sub
  refine ⟨L, T \ L, ?_, ?_, ?_, ne, disjoint_sdiff, ⟨a, mem_filter.mpr ⟨ha, .refl⟩⟩,
    ⟨b, mem_sdiff.mpr ⟨hb, fun h => no (mem_filter.mp h).2⟩⟩, ?_⟩
  · rw [cov, show T = (S.erase x).erase y from rfl,
      insert_erase (mem_erase.mpr ⟨ne.symm, hy⟩), insert_erase hx]
  · rw [cov]
    exact fun h => notMem_erase x S (mem_erase.mp h).2
  · rw [cov]
    exact notMem_erase y (S.erase x)
  · intro u hu v hv e
    obtain ⟨hv, out⟩ := mem_sdiff.mp hv
    exact out (mem_filter.mpr ⟨hv, (mem_filter.mp hu).2.tail ⟨e, hv⟩⟩)

namespace PairShores
variable (p : PairShores G S L R x y)
include p

theorem swap : PairShores G S R L x y :=
  ⟨by rw [union_comm, ← p.support], by rw [union_comm]; exact p.xout,
   by rw [union_comm]; exact p.yout, p.ne, p.dis.symm, p.right, p.left,
   fun v hv u hu e => p.apart u hu v hv e.symm⟩

theorem x_not : x ∉ R := fun h => p.xout (mem_union_right _ h)
theorem y_not : y ∉ R := fun h => p.yout (mem_union_right _ h)
theorem cover : S = insert x (insert y L) ∪ R := by rw [p.support, insert_union, insert_union]
theorem disjoint : Disjoint (insert x (insert y L)) R :=
  disjoint_insert_left.mpr ⟨p.x_not, disjoint_insert_left.mpr ⟨p.y_not, p.dis⟩⟩

theorem subset : insert x (insert y L) ⊆ S := p.cover.symm ▸ subset_union_left
theorem rsub : R ⊆ S := p.cover.symm ▸ subset_union_right
theorem hx : x ∈ S := p.subset (mem_insert_self ..)
theorem hy : y ∈ S := p.subset (mem_insert_of_mem (mem_insert_self ..))

theorem smaller : insert x (insert y L) ⊂ S := by
  obtain ⟨v, hv⟩ := p.right
  exact ⟨p.subset, fun h => disjoint_left.mp p.disjoint (h (p.rsub hv)) hv⟩

theorem boundary (u) (hu : u ∈ insert x (insert y L)) (v) (hv : v ∈ R)
    (e : G.Adj u v) : u = x ∨ u = y := by
  simp only [mem_insert] at hu
  exact hu.imp_right fun h => h.resolve_right (fun h => p.apart _ h v hv e)

theorem touches (h : CriticalOn G S) :
    (∃ v ∈ R, G.Adj x v) ∧ (∃ v ∈ R, G.Adj y v) := by
  have contact (a b) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
      (na : a ∉ R) (nb : b ∉ R) (pair : ∀ u, u = x ∨ u = y → u = a ∨ u = b) :
      ∃ v ∈ R, G.Adj a v := by
    have sub : R ⊆ S.erase b := fun v hv =>
      mem_erase.mpr ⟨fun e => nb (e ▸ hv), p.rsub hv⟩
    obtain ⟨v, hv, u, hu, out, e⟩ := exists_crossing (h.two_connected.2 b hb)
      sub p.right (mem_erase.mpr ⟨ab, ha⟩) na
    obtain ⟨ub, us⟩ := mem_erase.mp hu
    rw [p.cover, mem_union] at us
    have eq := (pair _ (p.boundary u (us.resolve_right out) v hv e.symm)).resolve_right ub
    exact ⟨v, hv, eq ▸ e.symm⟩
  exact ⟨contact x y p.hx p.hy p.ne p.x_not p.y_not (fun _ => id),
    contact y x p.hy p.hx p.ne.symm p.y_not p.x_not (fun _ => Or.symm)⟩

theorem incompatible (h : CriticalOn G S) {c d : V → ℕ}
    (hc : FourOn G (insert x (insert y L)) c) (hd : FourOn G (insert x (insert y R)) d) :
    ¬ (c x = c y ↔ d x = d y) := by
  intro match_pair
  have aligned : ∃ f, FourOn G (insert x (insert y R)) f ∧ f x = c x ∧ f y = c y := by
    have xb := hc.bound x (mem_insert_self ..)
    by_cases eq : c x = c y
    · refine ⟨_, hd.recolour (hd.bound _ (mem_insert_self ..)) xb,
        Equiv.swap_apply_left .., ?_⟩
      simp only [Function.comp_apply, ← match_pair.mp eq, ← eq, Equiv.swap_apply_left]
    · obtain ⟨f, hf, fx, fy, _⟩ := hd.align (mem_insert_self ..)
        (mem_insert_of_mem (mem_insert_self ..)) (mt match_pair.mpr eq)
        xb (hc.bound _ (mem_insert_of_mem (mem_insert_self ..))) eq
      exact ⟨f, hf, fx, fy⟩
  obtain ⟨f, hf, fx, fy⟩ := aligned
  have inside (u) (hu : u ∈ S) (out : u ∉ R) : u ∈ insert x (insert y L) :=
    (mem_union.mp (p.cover ▸ hu : u ∈ insert x (insert y L) ∪ R)).resolve_right out
  have tail (v) (hv : v ∈ R) : v ∈ insert x (insert y R) :=
    mem_insert_of_mem (mem_insert_of_mem hv)
  have cross (u) (hu : u ∈ S) (out : u ∉ R) (v) (hv : v ∈ R) (e : G.Adj u v) :
      c u ≠ f v := by
    rcases p.boundary _ (inside u hu out) _ hv e with rfl | rfl
    · rw [← fx]
      exact hf.valid _ (mem_insert_self ..) _ (tail v hv) e
    · rw [← fy]
      exact hf.valid _ (mem_insert_of_mem (mem_insert_self ..)) _ (tail v hv) e
  apply h.bad
  refine ⟨fun v => if v ∈ R then f v else c v, ?_, ?_⟩
  · intro u hu
    dsimp only; split
    · exact hf.bound u (tail u (by assumption))
    · exact hc.bound u (inside u hu (by assumption))
  · intro u hu v hv e
    by_cases a : u ∈ R <;> by_cases b : v ∈ R <;> simp only [a,b,↓reduceIte]
    · exact hf.valid _ (tail u a) _ (tail v b) e
    · exact (cross v hv b u a e.symm).symm
    · exact cross u hu a v b e
    · exact hc.valid _ (inside u hu a) _ (inside v hv b) e

theorem colour (h : CriticalOn G S) : ∃ c, FourOn G (insert x (insert y L)) c := by
  obtain ⟨c, b, t⟩ := h.colour_proper p.smaller
  exact ⟨c, b, t⟩

end PairShores

/-- The edge child will use the left shore, the split child the right. -/
structure OrderedShores (G : SimpleGraph V) (S L R : Finset V) (x y : V) : Prop
    extends PairShores G S L R x y where
  equal : ∀ c, FourOn G (insert x (insert y L)) c → c x = c y
  different : ∀ d, FourOn G (insert x (insert y R)) d → d x ≠ d y

theorem PairShores.order (p : PairShores G S L R x y) (h : CriticalOn G S) :
    OrderedShores G S L R x y ∨ OrderedShores G S R L x y := by
  obtain ⟨c, hc⟩ := p.colour h
  obtain ⟨d, hd⟩ := p.swap.colour h
  by_cases eq : c x = c y
  · have diff : d x ≠ d y := fun e => p.incompatible h hc hd (iff_of_true eq e)
    refine .inl ⟨p, ?_, fun f hf e => p.incompatible h hc hf (iff_of_true eq e)⟩
    intro f hf
    by_contra ne
    exact p.incompatible h hf hd (iff_of_false ne diff)
  · have same : d x = d y := by
      by_contra ne
      exact p.incompatible h hc hd (iff_of_false eq ne)
    refine .inr ⟨p.swap, ?_, fun f hf e => p.incompatible h hf hd (iff_of_true e same)⟩
    intro f hf
    by_contra ne
    exact p.incompatible h hc hf (iff_of_false eq ne)

end BK9.V3
