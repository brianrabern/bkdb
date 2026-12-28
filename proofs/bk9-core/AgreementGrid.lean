import AgreementDiamond

/-! Four choices on two nonadjacent boundary vertices. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T D : Finset V} {x y i : V} {c : V → ℕ}

namespace Grid
abbrev free (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (c : V → ℕ) (x : V) :=
  range 4 \ (anchors G R x).image c

theorem choices (hc : FourOn G (Common.off S T x y) c) (ne : x ≠ y) (miss : ¬ G.Adj x y)
    {a b} (ma : a ∈ free G (Common.off S T x y) c x)
    (mb : b ∈ free G (Common.off S T x y) c y) :
    ∃ d, FourOn G (S \ T) d ∧ d x = a ∧ d y = b ∧
      ∀ v ∈ Common.off S T x y, d v = c v := by
  let f (w : V) := if w = x then a else if w = y then b else c w
  have keep (w) (m : w ∈ Common.off S T x y) : f w = c w := by
    have n := (mem_sdiff.mp m).2
    simp only [mem_insert,mem_singleton,not_or] at n
    simp [f,n]
  have outside {w} (m : w ∈ S \ T) (nx : w ≠ x) (ny : w ≠ y) :
      w ∈ Common.off S T x y := mem_sdiff.mpr ⟨m,by simp [nx,ny]⟩
  have edge {w u} (m : w ∈ S \ T) (l : u ∈ Common.off S T x y) (e : G.Adj w u) :
      f w ≠ f u := by
    rw [keep u l]
    by_cases nx : w = x
    · subst w
      simp only [f,↓reduceIte]
      exact fun g => (mem_sdiff.mp ma).2 (mem_image.mpr ⟨u,mem_anchors.mpr ⟨l,e⟩,g.symm⟩)
    by_cases ny : w = y
    · subst w
      simp only [f,nx,↓reduceIte]
      exact fun g => (mem_sdiff.mp mb).2 (mem_image.mpr ⟨u,mem_anchors.mpr ⟨l,e⟩,g.symm⟩)
    rw [keep w (outside m nx ny)]
    exact hc.valid _ (outside m nx ny) _ l e
  refine ⟨f,⟨?_,?_⟩,by simp [f],by simp [f,ne.symm],keep⟩
  · intro w m
    by_cases nx : w = x
    · simpa [f,nx] using mem_range.mp (mem_sdiff.mp ma).1
    by_cases ny : w = y
    · simpa [f,nx,ny,ne.symm] using mem_range.mp (mem_sdiff.mp mb).1
    rw [keep w (outside m nx ny)]
    exact hc.bound _ (outside m nx ny)
  intro w m u l e
  by_cases a : w ∈ Common.off S T x y
  · exact (edge l a e.symm).symm
  by_cases b : u ∈ Common.off S T x y
  · exact edge m b e
  simp only [Common.off,mem_sdiff,m,l,mem_insert,mem_singleton] at a b
  have := e.ne
  have := e.symm
  grind

/-- A root with at most one internal neighbor can block at most one
choice plus its internal degree. The exterior is held fixed. -/
theorem cost (low : T ⊆ lowPart G 4 S) (m : i ∈ T) (di : degIn G T i ≤ 1)
    (a : x ∈ anchors G (S \ T) i) (b : y ∈ anchors G (S \ T) i) (ne : x ≠ y)
    (hc : FourOn G (Common.off S T x y) c)
    {P : Finset (ℕ × ℕ)} {A B : Finset ℕ} (sub : P ⊆ A ×ˢ B) (dis : Disjoint A B)
    (bad : ∀ t ∈ P, ∃ d, FourOn G (S \ T) d ∧ d x = t.1 ∧ d y = t.2 ∧
      (∀ v ∈ Common.off S T x y, d v = c v) ∧ Set.InjOn d ↑(anchors G (S \ T) i)) :
    P.card ≤ 1 + degIn G T i := by
  by_cases empty : P = ∅
  · simp [empty]
  let W := anchors G (Common.off S T x y) i
  have part : anchors G (S \ T) i = insert x (insert y W) := by
    ext w
    simp only [W,Common.off,mem_insert,mem_anchors,mem_sdiff,mem_singleton] at *
    grind
  have away {w} (n : w ∈ W) : w ≠ x ∧ w ≠ y := by
    simpa using (mem_sdiff.mp (mem_anchors.mp n).1).2
  have into {w} (n : w ∈ W) : w ∈ anchors G (S \ T) i := by rw [part]; simp [n]
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset (low.trans (filter_subset ..)),(mem_filter.mp (low m)).2,
    show degIn G (S \ T) i = W.card + 1 + 1 by
      rw [degIn,part,card_insert_of_notMem (by simp [ne,show x ∉ W from fun n => (away n).1 rfl]),
        card_insert_of_notMem (fun n => (away n).2 rfl)]] at sum
  have inj : Set.InjOn c ↑W := by
    obtain ⟨t,l⟩ := ne_empty_iff_nonempty.mp empty
    obtain ⟨d,_,_,_,k,j⟩ := bad t l
    intro u um v vm e
    apply j (into um) (into vm)
    rwa [k u (mem_anchors.mp um).1,k v (mem_anchors.mp vm).1]
  let F := free G (Common.off S T x y) c i
  have sf : F.card = 2 + degIn G T i := by
    change #(range 4 \ W.image c) = _
    rw [card_sdiff_of_subset (image_subset_iff.mpr fun w n =>
      mem_range.mpr (hc.bound _ (mem_anchors.mp n).1)),card_range,card_image_of_injOn inj]
    omega
  have bound : P ⊆ (A ∩ F) ×ˢ (B ∩ F) := by
    intro t l
    obtain ⟨d,v,r,s,k,j⟩ := bad t l
    have avail {w} (u : w ∈ anchors G (S \ T) i) (o : w ∉ W) : d w ∈ F := by
      refine mem_sdiff.mpr ⟨mem_range.mpr (v.bound _ (mem_anchors.mp u).1),?_⟩
      rintro mem
      obtain ⟨z,n,h⟩ := mem_image.mp mem
      rw [← k z (mem_anchors.mp n).1] at h
      exact o (j (into n) u h ▸ n)
    obtain ⟨l₁,l₂⟩ := mem_product.mp (sub l)
    exact mem_product.mpr ⟨mem_inter.mpr ⟨l₁,r ▸ avail a (fun n => (away n).1 rfl)⟩,
      mem_inter.mpr ⟨l₂,s ▸ avail b (fun n => (away n).2 rfl)⟩⟩
  have total := card_le_card (union_subset (inter_subset_right (s₁ := A) (s₂ := F))
    (inter_subset_right (s₁ := B)))
  rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),sf] at total
  apply (card_le_card bound).trans
  rw [card_product]
  generalize #(A ∩ F) = l at *
  generalize #(B ∩ F) = r at *
  have : l ≤ 3 := by omega
  interval_cases l <;> simp <;> omega


/-- Any collection of low components may be used. One common contact
per component suffices. Count an isolated root once and a leaf twice. -/
theorem four (crit : CriticalOn G S) (f : Frame G S)
    (low : T ⊆ lowPart G 4 S) (sx : x ∈ S \ T) (sy : y ∈ S \ T)
    (ne : x ≠ y) (miss : ¬ G.Adj x y)
    (dx : 3 ≤ degIn G T x) (dy : 3 ≤ degIn G T y)
    (roots : D ⊆ T) (leaf : ∀ i ∈ D, degIn G T i ≤ 1)
    (l : ∀ i ∈ D, G.Adj x i) (r : ∀ i ∈ D, G.Adj y i)
    (cover : ∀ w ∈ T, ∃ i ∈ D, Reach G T w i) :
    4 ≤ ∑ i ∈ D, (1 + degIn G T i) := by
  classical
  let R := Common.off S T x y
  have sub : R ⊂ S :=
    ⟨sdiff_subset.trans sdiff_subset,fun h =>
      (mem_sdiff.mp (h (mem_sdiff.mp sx).1)).2 (mem_insert_self ..)⟩
  obtain ⟨c,b,v⟩ := crit.colour_proper sub
  have hc : FourOn G R c := ⟨b,v⟩
  have two {u} (m : u ∈ S \ T) (d : 3 ≤ degIn G T u) : 2 ≤ #(free G R c u) := by
    have k := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) u
    rw [union_sdiff_of_subset (low.trans (filter_subset ..))] at k
    have w := f.cap _ (mem_sdiff.mp m).1
    have small : #((anchors G R u).image c) ≤ degIn G (S \ T) u :=
      card_image_le.trans (degIn_mono sdiff_subset u)
    apply le_trans _ (le_card_sdiff ..)
    rw [card_range]
    omega
  let A := free G R c x
  let B := free G R c y
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a u w
    obtain ⟨d,g,j,k,_⟩ := choices hc ne miss u w
    apply crit.bad (g.extend_repeats low ?_)
    intro z m
    obtain ⟨i,n,p⟩ := cover z m
    exact ⟨i,roots n,fun inj => ne (inj
      (mem_anchors.mpr ⟨sx,(l i n).symm⟩) (mem_anchors.mpr ⟨sy,(r i n).symm⟩)
      (j.trans k.symm)),p⟩
  let bad (i : V) := (A ×ˢ B).filter (fun t => ∃ d, FourOn G (S \ T) d ∧
    d x = t.1 ∧ d y = t.2 ∧ (∀ z ∈ R, d z = c z) ∧ Set.InjOn d ↑(anchors G (S \ T) i))
  have all : A ×ˢ B ⊆ D.biUnion bad := by
    intro t m
    obtain ⟨u,w⟩ := mem_product.mp m
    obtain ⟨d,g,j,k,keep⟩ := choices hc ne miss u w
    by_contra no
    apply crit.bad (g.extend_repeats low ?_)
    intro z n
    obtain ⟨i,a,p⟩ := cover z n
    exact ⟨i,roots a,fun inj => no (mem_biUnion.mpr ⟨i,a,
      mem_filter.mpr ⟨m,d,g,j,k,keep,inj⟩⟩),p⟩
  have count : 4 ≤ #(A ×ˢ B) := by
    rw [card_product]
    exact Nat.mul_le_mul (two sx dx) (two sy dy)
  refine count.trans ((card_le_card all).trans (card_biUnion_le.trans (sum_le_sum ?_)))
  intro i m
  exact cost low (roots m) (leaf i m) (mem_anchors.mpr ⟨sx,(l i m).symm⟩)
    (mem_anchors.mpr ⟨sy,(r i m).symm⟩) ne hc (filter_subset ..) dis
    (fun _ a => (mem_filter.mp a).2)
end Grid


theorem Common.highClique (p : Common G S T x y) (crit : CriticalOn G S)
    (f : Frame G S) (hx : HighAt G S x) (hy : HighAt G S y) : CliqueOn G T := by
  have low : T ⊆ lowPart G 4 S :=
    fun i m => cold crit f hx hy p.ne p.miss (p.sub m) (p.l i m) (p.r i m)
  have grid {D : Finset V} (sub : D ⊆ T) (leaf : ∀ i ∈ D, degIn G T i ≤ 1)
      (cover : ∀ w ∈ T, ∃ i ∈ D, Reach G T w i) :=
    Grid.four crit f low (mem_sdiff.mpr ⟨p.sx,p.out.1⟩) (mem_sdiff.mpr ⟨p.sy,p.out.2⟩)
      p.ne p.miss (p.size ▸ card_le_card (show T ⊆ anchors G T x from
        fun i m => mem_anchors.mpr ⟨m,p.l i m⟩))
      (p.size ▸ card_le_card (show T ⊆ anchors G T y from
        fun i m => mem_anchors.mpr ⟨m,p.r i m⟩))
      sub leaf (fun i m => p.l i (sub m)) (fun i m => p.r i (sub m)) cover
  intro a ma b mb ab
  by_contra no
  obtain ⟨c,mc,k⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair ab).trans_lt (show 2 < T.card by rw [p.size]; decide))
  simp only [mem_insert,mem_singleton,not_or] at k
  have eq : ({a,b,c} : Finset V) = T := eq_of_subset_of_card_le
    (insert_subset ma (insert_subset mb (singleton_subset_iff.mpr mc)))
    (by rw [p.size,card_eq_three.mpr ⟨a,b,c,ab,Ne.symm k.1,Ne.symm k.2,rfl⟩])
  have cases (i) (m : i ∈ T) : i = a ∨ i = b ∨ i = c := by simpa [← eq] using m
  have rev : ¬ G.Adj b a := fun e => no e.symm
  have da : degIn G T a ≤ 1 := card_le_one.mpr (by
    intro u m v n
    obtain ⟨mu,eu⟩ := mem_anchors.mp m
    obtain ⟨mv,ev⟩ := mem_anchors.mp n
    have := cases u mu
    have := cases v mv
    have := eu.ne
    have := ev.ne
    grind)
  have db : degIn G T b ≤ 1 := card_le_one.mpr (by
    intro u m v n
    obtain ⟨mu,eu⟩ := mem_anchors.mp m
    obtain ⟨mv,ev⟩ := mem_anchors.mp n
    have := cases u mu
    have := cases v mv
    have := eu.ne
    have := ev.ne
    grind)
  by_cases both : G.Adj a c ∧ G.Adj b c
  · have cov : ∀ w ∈ T, ∃ i ∈ ({a} : Finset V), Reach G T w i := by
      intro w m
      refine ⟨a,by simp,?_⟩
      rcases cases w m with rfl|rfl|rfl
      · exact .refl
      · exact .head ⟨both.2,mc⟩ (.single ⟨both.1.symm,ma⟩)
      exact .single ⟨both.1.symm,ma⟩
    have t := grid (singleton_subset_iff.mpr ma) (by simpa) cov
    rw [sum_singleton] at t
    omega
  by_cases some : G.Adj a c ∨ G.Adj b c
  · have cov : ∀ w ∈ T, ∃ i ∈ ({a,b} : Finset V), Reach G T w i := by
      intro w m
      rcases cases w m with rfl|rfl|rfl
      · exact ⟨w,by simp,.refl⟩
      · exact ⟨w,by simp,.refl⟩
      rcases some with d|d
      · exact ⟨a,by simp,.single ⟨d.symm,ma⟩⟩
      exact ⟨b,by simp,.single ⟨d.symm,mb⟩⟩
    have t := grid (insert_subset ma (singleton_subset_iff.mpr mb))
      (by simpa using And.intro da db) cov
    rw [sum_insert (by simp [ab]),sum_singleton] at t
    have edge (i) (pos : 0 < degIn G T i) (m : i = a ∨ i = b) : G.Adj i c := by
      obtain ⟨j,n,e⟩ := degIn_pos_iff.mp pos
      have := e.ne
      have := cases j n
      grind
    exact both ⟨edge a (by omega) (.inl rfl),edge b (by omega) (.inr rfl)⟩
  have zero (i) (m : i ∈ T) : degIn G T i = 0 := by
    by_contra pos
    obtain ⟨j,n,e⟩ := degIn_pos_iff.mp (Nat.pos_of_ne_zero pos)
    have := e.ne
    have := e.symm
    have := cases i m
    have := cases j n
    grind
  have t := grid (Finset.Subset.refl T) (fun i m => by rw [zero i m]; decide)
    (fun w m => ⟨w,m,.refl⟩)
  rw [sum_congr rfl (g := fun _ => 1) (fun i m => by rw [zero i m]),sum_const,p.size] at t
  contradiction

end BK9.V3.Agreement
