import AgreementEdgeRows

/-! A connected deletion of residual degree at most four cannot
separate two pairs of a forced rainbow. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {L B P : Finset V}

def RainbowOn (G : SimpleGraph V) (R P : Finset V) : Prop :=
  P ⊆ R ∧ ∀ c, FourOn G R c → Set.InjOn c ↑P

def Between (G : SimpleGraph V) (W L B : Finset V) :=
  ∃ x ∈ L, ∃ y ∈ B, Reach G W x y

def FromSide (G : SimpleGraph V) (W L : Finset V) (u : V) :=
  ∃ i ∈ L, Reach G W i u

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem paintSide (hc : FourOn G W c) (L : Finset V) {a b : ℕ} (l : a < 4) (r : b < 4) :
    FourOn G W (fun u => if FromSide G W L u then Equiv.swap a b (c u) else c u) := by
  have closed {i j} (p : FromSide G W L i) (m : j ∈ W) (e : G.Adj i j) :
      FromSide G W L j := by
    obtain ⟨k,n,t⟩ := p
    exact ⟨k,n,t.tail ⟨e,m⟩⟩
  constructor
  · intro i m
    split
    · by_cases k : c i = a
      · rw [k,Equiv.swap_apply_left]; exact r
      by_cases t : c i = b
      · rw [t,Equiv.swap_apply_right]; exact l
      rw [Equiv.swap_apply_of_ne_of_ne k t]
      exact hc.bound _ m
    exact hc.bound _ m
  intro i m j n e
  have d := hc.valid i m j n e
  split_ifs with h k k
  · exact (Equiv.swap a b).injective.ne d
  · exact (k (closed h n e)).elim
  · exact (h (closed k m e.symm)).elim
  exact d

omit [Fintype V] [DecidableRel G.Adj] in
theorem twoTurns (hc : FourOn G W c) (m : u ∈ W) (n : v ∈ W)
    (left : FromSide G W L u) (right : ¬ FromSide G W L v)
    (l : L ⊆ W) (r : B ⊆ W) (a : 1 < L.card) (b : 1 < B.card)
    (sep : ¬ Between G W L B)
    (must : ∀ f, FourOn G W f → f u = f v → Set.InjOn f ↑(L ∪ B)) : False := by
  let f := fun j => if FromSide G W L j then Equiv.swap (c u) (c v) (c j) else c j
  have g : FourOn G W f := paintSide hc L (hc.bound _ m) (hc.bound _ n)
  have eq : f u = f v := by simp [f,left,right]
  have inj := must f g eq
  have pick {T : Finset V} (s : T ⊆ L ∪ B) (t : 1 < T.card) :
      ∃ i ∈ T, f u ≠ f i := by
    obtain ⟨i,p⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨j,q,d⟩ := exists_mem_ne t i
    by_cases k : f u = f i
    · exact ⟨j,q,fun z => d (inj (s q) (s p) (z.symm.trans k))⟩
    exact ⟨i,p,k⟩
  obtain ⟨i,p,d⟩ := pick subset_union_left a
  obtain ⟨j,q,e⟩ := pick subset_union_right b
  have t := must _ (paintSide g L (g.bound _ (l p)) (g.bound _ (r q))) (by
    rw [ite_eq_left left,ite_eq_right right,Equiv.swap_apply_of_ne_of_ne d e,eq])
  have inl : FromSide G W L i := ⟨i,p,.refl⟩
  have out : ¬ FromSide G W L j := by
    rintro ⟨z,w,k⟩
    exact sep ⟨z,w,j,q,k⟩
  have same : i = j := t (mem_union_left _ p) (mem_union_right _ q)
    (by simp only [ite_eq_left inl,ite_eq_right out,Equiv.swap_apply_left])
  exact out (same ▸ inl)


omit [Fintype V] [DecidableRel G.Adj] in
theorem RainbowOn.cross (pin : RainbowOn G R (L ∪ B)) (col : ColOn G R 4)
    (a : 1 < L.card) (b : 1 < B.card) : Between G R L B := by
  by_contra sep
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨v,n⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨c,g,h⟩ := col
  refine twoTurns (show FourOn G R c from ⟨g,h⟩) (pin.1 (mem_union_left _ m))
    (pin.1 (mem_union_right _ n)) ⟨u,m,.refl⟩ ?_ (subset_union_left.trans pin.1)
    (subset_union_right.trans pin.1) a b sep (fun f t _ => pin.2 f t)
  rintro ⟨j,k,p⟩
  exact sep ⟨j,k,v,n,p⟩

omit [Fintype V] in
theorem RainbowOn.balanced (pin : RainbowOn G R (L ∪ B)) (col : ColOn G R 4)
    (a : 1 < L.card) (b : 1 < B.card) (sub : D ⊆ R)
    (cn : ConnOn G D) (lo : ∀ i ∈ D, degIn G R i ≤ 4)
    (outside : L ∪ B ⊆ R \ D) : Between G (R \ D) L B := by
  by_contra sep
  let F := D.powerset.filter fun T => ConnOn G T ∧ ¬ Between G (R \ T) L B
  obtain ⟨T,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cn,sep⟩⟩)
  obtain ⟨k,t,no⟩ := mem_filter.mp m
  have td := mem_powerset.mp k
  have out := outside.trans (sdiff_subset_sdiff (Subset.refl R) td)
  have l := subset_union_left.trans out
  have r := subset_union_right.trans out
  have pos : T.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty] at no
    exact no (pin.cross col a b)
  have rem : ∃ i ∈ T, ConnOn G (T.erase i) := by
    by_cases big : 1 < T.card
    · obtain ⟨i,p,_,_,_,d,_⟩ := twoRemovable t big
      exact ⟨i,p,d⟩
    obtain ⟨i,p⟩ := pos
    have eq : T.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem p]; omega)
    exact ⟨i,p,by rw [eq]; intro j n; simp at n⟩
  obtain ⟨i,o,cnt⟩ := rem
  have hit : Between G (R \ T.erase i) L B := by
    by_contra fail
    exact (card_erase_lt_of_mem o).not_ge (best _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans td),cnt,fail⟩))
  obtain ⟨x,xm,y,ym,path⟩ := hit
  have inc : R \ T.erase i ⊆ insert i (R \ T) := by
    intro j n
    obtain ⟨s,w⟩ := mem_sdiff.mp n
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun d =>
      mem_sdiff.mpr ⟨s,fun g => w (mem_erase.mpr ⟨d,g⟩)⟩)
  have far : ¬ Reach G (R \ T) x y := fun g => no ⟨x,xm,y,ym,g⟩
  have io : i ∉ R \ T := fun g => (mem_sdiff.mp g).2 o
  have p := Reach.mono path inc
  obtain ⟨u,um,e,xu⟩ := enter (l xm) far io p
  obtain ⟨v,vm,g,yv⟩ := enter (r ym) (fun z => far (Reach.symm z (r ym))) io
    (Reach.symm p (mem_insert_of_mem (l xm)))
  have right : ¬FromSide G (R \ T) L v := by
    rintro ⟨z,n,k⟩
    exact no ⟨z,n,y,ym,k.trans (Reach.symm yv (r ym))⟩
  obtain ⟨c,f,j⟩ := col
  have hc := (show FourOn G R c from ⟨f,j⟩).restrict
    (show R \ T ⊆ R from sdiff_subset) (fun _ _ _ _ e => e)
  apply twoTurns hc um vm ⟨x,xm,xu⟩ right l r a b no
  intro d hd same
  have piece : Piece G R T T :=
    ⟨td.trans sub,Subset.rfl,t,fun _ _ _ n _ => n,fun _ n => lo _ (td n)⟩
  have good : ListCol G T (residual G R T d) := by
    by_contra bad
    have eq : u = v := piece.inj bad o (mem_anchors.mpr ⟨um,e⟩) (mem_anchors.mpr ⟨vm,g⟩) same
    exact right ⟨x,xm,eq ▸ xu⟩
  obtain ⟨w,hw,keep⟩ := restore hd good
  exact fun _ m _ n k => pin.2 _ hw m n
    ((keep _ (out m)).trans (k.trans (keep _ (out n)).symm))

end BK9.V3.Agreement
