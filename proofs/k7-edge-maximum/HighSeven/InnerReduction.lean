import HighSeven.Merging
import HighSeven.Splits
import HighSeven.Priorities

/-! ## CompleteInner -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Ordinary)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {R : Finset V}
  {p q t v : V}

theorem Step.stain (s : Step E R J) (k : Cluster E) (n : ¬ HasK6 J) (a : Exc E p q t v)
    {c : V → ℕ} (h : Stain J {p,q,t} v c) : ∃ d, Stain E {p,q,t} v d := by
  cases s with
  | many m sz b far ct =>
    exact Many.restore ⟨m,sz,b,fun i f => (far i f).1⟩ far ct k n a h
  | single b far => exact b.restore far k n a h
  | merge f far => exact f.restore far k n a h

/-- C072 with no restriction on larger edges. -/
theorem stain (m : Hyp E) (k : Cluster E) (n : ¬ HasK6 E) (a : Exc E p q t v) :
    ∃ c, Stain E {p,q,t} v c := by
  suffices ∀ r, ∀ J : Finset (Finset V), (verts J).card = r →
      Hyp J → Cluster J → ¬ HasK6 J → Exc J p q t v → ∃ c, Stain J {p,q,t} v c from
    this _ E rfl m k n a
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro J sz h b nk e
    by_cases o : Ordinary J ∅
    · obtain ⟨K,s,t⟩ := descend h nk (emptyQuiet J) o
      obtain ⟨_,w⟩ := ih _ (s.smaller.trans_eq sz) K rfl s.child.1 (s.cluster b) t (s.allExc h b t e)
      exact s.stain b t e w
    obtain ⟨D,X,showing⟩ := Basis.showAll h b o
    exact (showing v ⟨_,_,_,e⟩).stain b e

theorem paintInput (V : Type) [DecidableEq V] : PaintInput V := by
  intro E m k n p q t v a _ _
  obtain ⟨_,h⟩ := stain m k n a
  exact h.paint

/-- C073, including its induction inputs and both protected paths. -/
theorem force (m : Hyp E) (k : Cluster E) (a : Exc E p q t v) (u : Pairs E {p,q,t}) :
    HasK6 E := finish (pairInput V) (paintInput V) m k a u

/-- The graph case requires no hypotheses on the number of exceptions. -/
theorem graph (m : Hyp E) (k : Cluster E) (u : ∀ g ∈ E, g.card = 2) : HasK6 E := by
  by_contra n
  obtain ⟨_,_,⟨_,_,_,a⟩,_⟩ := pairInput V E m k n
  exact n (force m k a fun _ _ g gm _ => u _ gm)
end BK9.F.Inner

end

/-! ## Eight -/

section
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem outer {K : Finset V} {n : ℕ} (h : G.IsNClique n K) {x : V} (hx : x ∈ K) :
    degIn G (univ \ K) x + n = G.degree x + 1 := by
  have ha := degIn_union (G := G) (sdiff_disjoint (s := K) (t := univ)) x
  rw [sdiff_union_of_subset (subset_univ K), degIn_univ] at ha
  have hc : CliqueOn G K := fun _ hu _ hv hne => h.isClique hu hv hne
  have hb := hc.degIn_add_one hx
  rw [h.card_eq] at hb
  omega

theorem eight_unique_low (m : Minimum G) {K : Finset V} (h : G.IsNClique 8 K)
    {a b : V} (ha : a ∈ K) (hb : b ∈ K) (da : G.degree a ≠ 9) (db : G.degree b ≠ 9) :
    a = b := by
  by_contra ab
  have g := m.childMinimal
  let R := univ \ K
  have one : ∀ v ∈ K, G.degree v ≠ 9 → ∃ x, anchors G R v = {x} := by
    intro v hv dv
    have h₁ := m.crit.le_degIn (mem_univ v)
    rw [degIn_univ] at h₁
    have h₂ := outer h hv
    have h₃ := m.degree_le v
    apply card_eq_one.mp
    change degIn G (univ \ K) v = 1
    omega
  obtain ⟨x, ax⟩ := one a ha da
  obtain ⟨y, by'⟩ := one b hb db
  obtain ⟨hx, hax⟩ := mem_anchors.mp (ax.symm ▸ mem_singleton_self x : x ∈ anchors G R a)
  obtain ⟨hy, hby⟩ := mem_anchors.mp (by'.symm ▸ mem_singleton_self y : y ∈ anchors G R b)
  have xy : x ≠ y := by
    intro he
    subst y
    have small := g.degIn_eight_le_one K h x (mem_sdiff.mp hx).2
    exact ab (card_le_one.mp small a (mem_anchors.mpr ⟨ha,hax.symm⟩)
      b (mem_anchors.mpr ⟨hb,hby.symm⟩))
  have bound : ∀ {u v}, v ∈ K → G.Adj v u → degIn G R u ≤ 8 := by
    intro u v hv e
    have hp : 0 < degIn G K u := card_pos.mpr ⟨v, mem_anchors.mpr ⟨hv, e.symm⟩⟩
    change degIn G (univ \ K) u ≤ 8
    have := deg_compl g K u
    omega
  have pr : R ≠ univ := fun he => (mem_sdiff.mp (show a ∈ R from he.symm ▸ mem_univ a)).2 ha
  obtain ⟨c, hc, hc', sepXY⟩ := g.exists_ne pr hx hy xy (bound ha hax) (bound hb hby)
  let P : Finset V := {a,b}
  have sub : P ⊆ K := insert_subset ha (singleton_subset_iff.mpr hb)
  have p2 : P.card = 2 := by simp [P,ab]
  have eq : R ∪ K \ P = univ \ P := by
    ext v
    simp only [R, mem_union, mem_sdiff, mem_univ, true_and]
    have := @sub v
    tauto
  have de : ∀ v ∈ K \ P, degIn G (R ∪ K \ P) v ≤ 7 := by
    intro v hv
    obtain ⟨vk,vp⟩ := mem_sdiff.mp hv
    rw [eq]
    have small := deg_compl g P v
    have both := le_degIn_of_subset (G := G) (v := v) (Subset.refl P)
      (fun u hu => h.isClique vk (sub hu) (fun e => vp (e.symm ▸ hu)))
    omega
  obtain ⟨d, hd, good⟩ := extend_greedy (show Good G c R from ⟨hc,hc'⟩)
    (disjoint_sdiff.mono_left (sdiff_subset (s := K) (t := P))) de
  rw [eq] at good
  have lost : ∀ v ∈ P, (anchors G (univ \ P) v \ (K \ P)).card ≤ 1 := by
    intro v hv
    have e : (anchors G (univ \ P) v \ (K \ P)) ⊆ anchors G R v := by
      intro w hw
      obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
      obtain ⟨hw, he⟩ := mem_anchors.mp hw
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun wk =>
        hn (mem_sdiff.mpr ⟨wk, (mem_sdiff.mp hw).2⟩)⟩, he⟩
    refine (card_le_card e).trans ?_
    rcases mem_insert.mp hv with rfl | h'
    · rw [ax,card_singleton]
    · rw [mem_singleton.mp h',by',card_singleton]
  obtain ⟨i, -, hi⟩ := obstr g good ((K \ P).image d)
    (by have := card_image_le (f := d) (s := K \ P)
        rw [card_sdiff_of_subset sub, h.card_eq, p2] at this
        omega) (fun s hs => mem_image_of_mem d hs) lost
  have same : ∀ v ∈ P, ∀ u, anchors G R v = {u} → c u = i := by
    intro v hv u hu
    obtain ⟨t, tp, tn, vt, ti⟩ := hi v hv
    have tr : t ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun tk => tn (mem_sdiff.mpr ⟨tk,tp⟩)⟩
    have tu : t = u := mem_singleton.mp (hu ▸ (mem_anchors.mpr ⟨tr,vt⟩ : t ∈ anchors G R v))
    exact tu ▸ (hd t tr).symm.trans ti
  exact sepXY ((same a (by simp [P]) x ax).trans (same b (by simp [P]) y by').symm)

theorem eight_high (m : Minimum G) {K : Finset V} (h : G.IsNClique 8 K) :
    ∃ Q ⊆ K, G.IsNClique 7 Q ∧ ∀ v ∈ Q, G.degree v = 9 := by
  obtain ⟨x, hx, rest⟩ : ∃ x ∈ K, ∀ v ∈ K, v ≠ x → G.degree v = 9 := by
    by_cases low : ∃ x ∈ K, G.degree x ≠ 9
    · obtain ⟨x,hx,dx⟩ := low
      exact ⟨x,hx, fun v hv ne => by_contra fun dv => ne (eight_unique_low m h hv hx dv dx)⟩
    push Not at low
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [h.card_eq]; decide)
    exact ⟨x,hx,fun v hv _ => low v hv⟩
  refine ⟨K.erase x,erase_subset _ _,⟨?_, by rw [card_erase_of_mem hx,h.card_eq]⟩,
    fun v hv => rest v (mem_erase.mp hv).2 (mem_erase.mp hv).1⟩
  exact fun _ ha _ hb => h.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2
end BK9.F

end

/-! ## Hall -/

section
open Finset
namespace BK9.F
variable {I : Type} [Fintype I]

/-- A failed extension at t traps all old lists on a large subset in its
original palette. No untouched list on that subset contains t. -/
theorem trap {L : I → Finset ℕ} {f : I → ℕ} (inj : Function.Injective f)
    (legal : ∀ i, f i ∈ L i) (D : I → Prop) [DecidablePred D] {t : ℕ}
    (size : ∀ i, Fintype.card I ≤ (L i).card + if D i then 1 else 2)
    (no : ¬ ∃ g : I → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i ∧ (D i → g i ≠ t)) :
    ∃ S : Finset I, Fintype.card I ≤ S.card + 1 ∧
      (∀ i ∈ S, L i ⊆ S.image f) ∧ ∀ i ∈ S, ¬ D i → t ∉ L i := by
  let A i := (L i).filter fun j => D i → j ≠ t
  have fail : ¬ ∀ S : Finset I, S.card ≤ (S.biUnion A).card := by
    intro h
    obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp h
    exact no ⟨g,hg,fun i => mem_filter.mp (hg' i)⟩
  push Not at fail
  obtain ⟨S, hs⟩ := fail
  let B := S.biUnion A
  have le : ∀ i ∈ S, L i ⊆ insert t B := by
    intro i hi j hj
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,fun _ => ne⟩⟩)
  have sb : S.image f ⊆ insert t B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact le i hi (legal i)
  have eq := eq_of_subset_of_card_le sb (by
    rw [card_image_of_injective _ inj]
    exact (card_insert_le ..).trans (by change B.card < S.card at hs; omega))
  have nt : t ∉ B := by
    intro ht
    rw [insert_eq_of_mem ht] at eq
    have := congrArg Finset.card eq
    rw [card_image_of_injective _ inj] at this
    change B.card < S.card at hs
    omega
  have sub : ∀ i ∈ S, L i ⊆ S.image f := by rw [eq]; exact le
  refine ⟨S,?_,sub,fun i hi hn h => nt (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨h,fun d => absurd d hn⟩⟩)⟩
  have ht : t ∈ S.image f := by rw [eq]; exact mem_insert_self ..
  obtain ⟨i,hi,hit⟩ := mem_image.mp ht
  have di : D i := by
    by_contra nd
    exact nt (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hit ▸ legal i,fun d => absurd d nd⟩⟩)
  have h₁ := size i
  rw [ite_eq_left di] at h₁
  have h₂ := card_le_card (sub i hi)
  rw [card_image_of_injective _ inj] at h₂
  omega

theorem two_missed [DecidableEq I] {L : I → Finset ℕ} {f : I → ℕ} (inj : Function.Injective f)
    (legal : ∀ i, f i ∈ L i) (D : I → Prop) [DecidablePred D] {X : Finset ℕ}
    (size : ∀ i, Fintype.card I ≤ (L i).card + if D i then 1 else 2)
    (no : ∀ t ∈ X, ¬ ∃ g : I → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i ∧ (D i → g i ≠ t))
    {a b : I} (ha : ¬ D a) (hb : ¬ D b) (ab : a ≠ b) : X.card ≤ 2 := by
  by_contra! h
  have miss : ∀ i, ¬ D i → ∃ S : Finset I, Fintype.card I ≤ S.card + 1 ∧
      (∀ j ∈ S, L j ⊆ S.image f) ∧ i ∉ S := by
    intro i hi
    by_contra! bad
    have small : L i ∪ X ⊆ univ.image f := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < X.card by omega)
        obtain ⟨S,hs,sub,-⟩ := trap inj legal D size (no t ht)
        exact image_mono f (subset_univ S) (sub i (bad S hs sub) hj)
      · by_contra notin
        exact no j hj ⟨f,inj,fun k => ⟨legal k,fun _ e => notin
          (mem_image.mpr ⟨k,mem_univ _,e⟩)⟩⟩
    have dis : Disjoint (L i) X := by
      rw [disjoint_left]
      intro t ht hx
      obtain ⟨S,hs,sub,avoid⟩ := trap inj legal D size (no t hx)
      exact avoid i (bad S hs sub) hi ht
    have bound := card_le_card small
    rw [card_union_of_disjoint dis, card_image_of_injective _ inj,card_univ] at bound
    have := size i
    rw [ite_eq_right hi] at this
    omega
  obtain ⟨S,hs,sub,sa⟩ := miss a ha
  obtain ⟨T,ht,tub,tb⟩ := miss b hb
  have large (s : Finset I) (u : Fintype.card I ≤ s.card + 1) (v : I) (w : v ∉ s) :
      insert v s = univ := eq_univ_of_card _ (by
        have := card_le_univ (insert v s)
        rw [card_insert_of_notMem w] at this ⊢
        omega)
  have ss := large _ hs a sa
  have tt := large _ ht b tb
  obtain ⟨j,hj,ja,jb⟩ : ∃ j, D j ∧ j ≠ a ∧ j ≠ b := by
    obtain ⟨t,tx⟩ := card_pos.mp (show 0 < X.card by omega)
    by_contra! hn
    apply no t tx
    refine ⟨f,inj,fun j => ⟨legal j,fun d _ => ?_⟩⟩
    exact hb ((hn j d (fun e => ha (e ▸ d))) ▸ d)
  have js := (mem_insert.mp (show j ∈ insert a S from ss.symm ▸ mem_univ j)).resolve_left ja
  have jt := (mem_insert.mp (show j ∈ insert b T from tt.symm ▸ mem_univ j)).resolve_left jb
  have h₁ := size j
  rw [ite_eq_left hj] at h₁
  have h₂ := card_le_univ (insert a S)
  rw [card_insert_of_notMem sa] at h₂
  have eq := eq_of_subset_of_card_le (sub j js) (by rw [card_image_of_injective _ inj]; omega)
  have bs := (mem_insert.mp (show b ∈ insert a S from ss.symm ▸ mem_univ b)).resolve_left ab.symm
  have bj : f b ∈ L j := by rw [eq]; exact mem_image_of_mem _ bs
  obtain ⟨k,hk,ek⟩ := mem_image.mp (tub j jt bj)
  exact tb (inj ek ▸ hk)
end BK9.F

end

/-! ## Tight -/

section
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fill {Q : Finset V} {c : V → ℕ} (good : Good G c (univ \ Q)) {g : Q → ℕ}
    (inj : Function.Injective g) (legal : ∀ i, g i ∈ range 8 \ seen G c (univ \ Q) i.val) :
    ColOn G univ 8 := by
  let f := fun v => if h : v ∈ Q then g ⟨v,h⟩ else c v
  have cross : ∀ u, ∀ hu : u ∈ Q, ∀ v ∉ Q, G.Adj u v → g ⟨u,hu⟩ ≠ c v := by
    intro u hu v hv e h
    exact (mem_sdiff.mp (legal ⟨u,hu⟩)).2
      (mem_seen.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,e,h.symm⟩)
  refine ⟨f,?_,?_⟩
  · intro u uh
    by_cases h : u ∈ Q
    · simpa [f,h] using mem_range.mp (mem_sdiff.mp (legal ⟨u,h⟩)).1
    · simpa [f,h] using good.1 u (mem_sdiff.mpr ⟨uh,h⟩)
  · intro u uh v vh e
    by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q <;> simp only [f,hu,hv,dite_true,dite_false]
    · exact fun eq => e.ne (congrArg Subtype.val (inj eq))
    · exact cross u hu v hv e
    · exact (cross v hv u hu e.symm).symm
    · exact good.2 u (mem_sdiff.mpr ⟨uh,hu⟩) v (mem_sdiff.mpr ⟨vh,hv⟩) e

/-- C002. If x misses two members of a clique, at most two colours
are available outside it, for each colouring with x deleted. -/
theorem two_colours (m : Minimum G) {Q : Finset V} {n : ℕ} (q : G.IsNClique n Q)
    {x a b : V} (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (ab : a ≠ b)
    (xa : ¬ G.Adj x a) (xb : ¬ G.Adj x b)
    {c : V → ℕ} (hc : Good G c (univ.erase x)) :
    (range 8 \ seen G c ((univ \ Q).erase x) x).card ≤ 2 := by
  let R := (univ \ Q).erase x
  have ex : x ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have sub : R ⊆ univ.erase x := erase_subset_erase x (subset_univ _)
  have mem (i : Q) : i.val ∈ univ.erase x :=
    mem_erase.mpr ⟨fun e => hx (e ▸ i.property),mem_univ _⟩
  let L (i : Q) := range 8 \ seen G c R i.val
  let f (i : Q) := c i.val
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    exact by_contra fun ne => hc.2 _ (mem i) _ (mem j) (q.isClique i.property j.property ne) e
  have legal : ∀ i, f i ∈ L i := by
    intro i
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.1 _ (mem i)),?_⟩
    intro s
    obtain ⟨y,hy,e,h⟩ := mem_seen.mp s
    exact hc.2 _ (mem i) _ (sub hy) e h.symm
  refine two_missed inj legal (fun i => G.Adj x i.val) ?_ ?_
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) xa xb (fun e => ab (congrArg Subtype.val e))
  · intro i
    change Fintype.card Q ≤ (range 8 \ seen G c R i.val).card + _
    rw [Fintype.card_coe,q.card_eq]
    have d := outer q i.property
    have k := m.degree_le i.val
    have h := degIn_insert_of_notMem (G := G) (x := i.val) (notMem_erase x (univ \ Q))
    rw [insert_erase ex] at h
    have l := le_card_sdiff (seen G c R i.val) (range 8)
    rw [card_range] at l
    have r := card_seen_le (G := G) c R i.val
    change degIn G (univ \ Q) i.val = degIn G R i.val + _ at h
    split
    · rename_i e
      rw [ite_eq_left e.symm] at h
      omega
    · rename_i e
      rw [ite_eq_right (fun k => e k.symm)] at h
      omega
  · intro t ht
    rintro ⟨g,gi,gl⟩
    have d := extend_one (hc.mono sub) (notMem_erase x (univ \ Q))
      (mem_range.mp (mem_sdiff.mp ht).1) (mem_sdiff.mp ht).2
    rw [insert_erase ex] at d
    apply m.crit.1
    refine fill d gi ?_
    intro i
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (gl i).1).1,?_⟩
    intro h
    obtain ⟨y,hy,e,ey⟩ := mem_seen.mp h
    by_cases eq : y = x
    · subst y
      rw [Function.update_self] at ey
      exact (gl i).2 e.symm ey.symm
    rw [Function.update_of_ne eq] at ey
    exact (mem_sdiff.mp (gl i).1).2 (mem_seen.mpr ⟨y,mem_erase.mpr ⟨eq,hy⟩,e,ey⟩)

theorem three (m : Minimum G) {Q : Finset V} {n : ℕ} (q : G.IsNClique n Q)
    {x a b : V} (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (ab : a ≠ b)
    (xa : ¬ G.Adj x a) (xb : ¬ G.Adj x b) : degIn G Q x ≤ 3 := by
  obtain ⟨c,hc⟩ := m.crit.2 x (mem_univ _)
  have small := two_colours m q hx ha hb ab xa xb (c := c) hc
  have h := le_card_sdiff (seen G c ((univ \ Q).erase x) x) (range 8)
  rw [card_range] at h
  have seenle := (card_seen_le (G := G) c ((univ \ Q).erase x) x).trans
    (degIn_mono (erase_subset _ _) x)
  have total := deg_compl m.childMinimal Q x
  omega
end BK9.F

end

/-! ## Labels -/

section
open Finset
namespace BK9.F
open Reverse
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T W S Q : Finset V}

def Pure (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∀ x ∉ Q, degIn G Q x ≤ 3

def Full (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∀ x ∈ Q, G.degree x = 9

def Alternative (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∃ K, G.IsNClique 8 K) ∨ ∃ K, G.IsNClique 7 K ∧ Pure G K ∧ Full G K

theorem high_of_alternative (m : Minimum G) (alt : Alternative G) :
    ∃ K, G.IsNClique 7 K ∧ Full G K := by
  rcases alt with ⟨K,hK⟩|⟨K,hK,_,hf⟩
  · obtain ⟨L,_,hL,hl⟩ := eight_high m hK
    exact ⟨L,hL,hl⟩
  · exact ⟨K,hK,hf⟩

theorem full_active (b : Active G Q) : Full G Q := by
  obtain ⟨y,D,R,h,rfl⟩ := b
  intro x hx
  have d : Disjoint D (insert y R) :=
    disjoint_insert_right.mpr ⟨h.feasible.notMem_left,h.feasible.2.2.1⟩
  have e := degIn_union (G := G) d x
  rw [h.feasible.union_insert_right,degIn_univ,h.mark_six hx,h.mark_clique.2 x hx] at e
  exact e

theorem full_label (a : Label G T S) : Full G T := by
  obtain ⟨Q,p,h,_,rfl,_⟩ := a
  exact fun x hx => full_active h x (mem_erase.mp hx).2

theorem two_misses (g : Minimum G) (q : G.IsNClique 7 Q)
    {x : V} (hx : x ∉ Q) (big : 3 < degIn G Q x)
    {i j : V} (hi : i ∈ Q) (hj : j ∈ Q) (ni : ¬ G.Adj x i) (nj : ¬ G.Adj x j) :
    i = j :=
  by_contra fun ne => not_lt_of_ge (three g q hx hi hj ne ni nj) big

/-- Disjoint return of C040 §3, with C068's weaker exclusion. -/
theorem disjoint_return (g : Minimum G) (a : Label G T (roof G Q))
    (b : Active G Q) (d : Disjoint T Q) : Alternative G := by
  have u := union_subset a.sub b.inside
  have k : G.IsNClique 7 (T ∪ Q) := by
    refine ⟨?_,by rw [card_union_of_disjoint d,a.three.card_eq,b.four.card_eq]⟩
    intro x hx y hy ne
    rcases mem_union.mp hy with t|q
    · exact a.universal t (u hx) ne
    exact mem_roof.mp (u hx) _ q ne
  by_cases big : ∃ K, G.IsNClique 8 K
  · exact .inl big
  refine .inr ⟨_,k,?_,fun x hx => (mem_union.mp hx).elim
    (full_label a x) (full_active b x)⟩
  intro x hx
  by_contra! many
  have ne : ∀ v ∈ T ∪ Q, x ≠ v := fun v hv eq => hx (eq.symm ▸ hv)
  have xr : x ∈ roof G Q := by
    by_cases sees : ∀ v ∈ Q, G.Adj x v
    · exact mem_roof.mpr fun v hv _ => sees v hv
    push Not at sees
    obtain ⟨i,hi,ni⟩ := sees
    apply a.common (by have := card_le_card u; rw [k.card_eq] at this; omega)
    intro j hj
    by_contra nj
    have eq := two_misses g k hx many (mem_union_left _ hj) (mem_union_right _ hi) nj ni
    exact disjoint_left.mp d hj (eq.symm ▸ hi)
  apply big
  refine ⟨insert x (T ∪ Q),k.insert ?_⟩
  intro v hv
  rcases mem_union.mp hv with t|q
  · exact a.universal t xr (ne v hv)
  exact mem_roof.mp xr v q (ne v hv)

/-- The at-issue degree and purity of the seventh position when a label
has exactly one position in addition to its two disjoint triples. -/
theorem one_extra (g : Minimum G) (no : ¬ Alternative G)
    (a : Label G T S) (b : Label G W S) (d : Disjoint T W)
    {e : V} (out : e ∉ T ∪ W) (s : S = insert e (T ∪ W)) :
    G.IsNClique 7 S ∧ Pure G S ∧ Full G (T ∪ W) ∧ G.degree e = 8 := by
  have u := union_subset a.sub b.sub
  have k : G.IsNClique 6 (T ∪ W) := by
    refine ⟨?_,by rw [card_union_of_disjoint d,a.three.card_eq,b.three.card_eq]⟩
    intro x hx y hy ne
    rcases mem_union.mp hy with t|w
    · exact a.universal t (u hx) ne
    exact b.universal w (u hx) ne
  have es : e ∈ S := s.symm ▸ mem_insert_self ..
  have q : G.IsNClique 7 S := by
    have j : ∀ v ∈ T ∪ W, G.Adj e v := by
      intro v hv
      have ne : e ≠ v := fun he => out (he.symm ▸ hv)
      exact (mem_union.mp hv).elim (fun t => a.universal t es ne) (fun w => b.universal w es ne)
    rw [s]
    exact k.insert j
  have p : Pure G S := by
    intro x hx
    by_contra! many
    have l : 6 ≤ S.card := by rw [q.card_eq]; decide
    obtain ⟨i,hi,ni⟩ : ∃ i ∈ T, ¬ G.Adj x i := by
      by_contra! h
      exact hx (a.common l h)
    obtain ⟨j,hj,nj⟩ : ∃ j ∈ W, ¬ G.Adj x j := by
      by_contra! h
      exact hx (b.common l h)
    have eq := two_misses g q hx many (a.sub hi) (b.sub hj) ni nj
    exact disjoint_left.mp d hi (eq.symm ▸ hj)
  have f : Full G (T ∪ W) := fun x hx => (mem_union.mp hx).elim (full_label a x) (full_label b x)
  refine ⟨q,p,f,?_⟩
  have el := g.crit.le_degIn (mem_univ e)
  rw [degIn_univ] at el
  have eu := g.degree_le e
  by_contra h
  apply no
  refine .inr ⟨S,q,p,?_⟩
  intro x hx
  rw [s] at hx
  rcases mem_insert.mp hx with rfl|h'
  · omega
  exact f x h'
end BK9.F

end

/-! ## GBridge -/

section
/- Ordinary graph bridge. The high-degree and cycle transfers follow the
local verified Branch.Bridge argument. -/
open Finset
namespace BK9.F
open Hyper Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L T W S : Finset V} {p q t v : V}

structure Projected (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : Prop where
  bad : ¬ ColOn G L 5
  hole : (removable G L 5).Nonempty
  deg : ∀ x ∈ removable G L 5, degIn G L x ≤ 6
  free : ∀ Q ⊆ L, ¬ G.IsNClique 6 Q

structure Chains (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V) : Prop where
  degree : ∀ x ∈ E, degIn G E x ≤ 2
  cycles : ∀ S ⊆ E, S.Nonempty → (∀ x ∈ S, 2 ≤ degIn G S x) →
    ∃ Q ⊆ S, G.IsNClique 3 Q

theorem Projected.chain (k : Projected G L) (s : Chains G (highs G L)) :
    Inner.Chain (edgeFam G L) := by
  have hi : ∀ v, High (edgeFam G L) v → v ∈ highs G L := by
    intro v h
    obtain ⟨d,r⟩ := (rem_edgeFam_iff k.bad).mp h.1
    exact mem_highs.mpr ⟨d,r,(hdeg_edgeFam d).symm.trans h.2⟩
  constructor
  · intro p x y z hp hx hy hz a b c i j l
    have m : ({x,y,z} : Finset V) ⊆ anchors G (highs G L) p := by
      exact insert_subset (mem_anchors.mpr ⟨hi _ hx,(oadj_edgeFam_iff.mp a).2.2⟩)
        (insert_subset (mem_anchors.mpr ⟨hi _ hy,(oadj_edgeFam_iff.mp b).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi _ hz,(oadj_edgeFam_iff.mp c).2.2⟩)))
    have h := (card_le_card m).trans (s.degree _ (hi _ hp))
    rw [card_insert_of_notMem (by simp [i,j]),card_pair l] at h
    contradiction
  · intro S n u two
    have sub : S ⊆ highs G L := fun _ h => hi _ (u _ h)
    obtain ⟨Q,v,q⟩ := s.cycles S sub n (by
      intro x hx
      obtain ⟨y,hy,z,hz,i,b,c⟩ := two x hx
      have t : {y,z} ⊆ anchors G S x := insert_subset (mem_anchors.mpr
        ⟨hy,(oadj_edgeFam_iff.mp b).2.2⟩) (singleton_subset_iff.mpr (mem_anchors.mpr
        ⟨hz,(oadj_edgeFam_iff.mp c).2.2⟩))
      exact (card_pair i) ▸ card_le_card t)
    have e (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (ne : x ≠ y) : OAdj (edgeFam G L) x y :=
      oadj_edgeFam_iff.mpr ⟨(mem_highs.mp (sub (v hx))).1,(mem_highs.mp (sub (v hy))).1,
        q.isClique hx hy ne⟩
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (by rw [q.card_eq]; decide : 2 < Q.card)
    exact ⟨x,v hx,y,v hy,z,v hz,e _ hx _ hy xy,e _ hx _ hz xz,e _ hy _ hz yz⟩

def Attached (G : SimpleGraph V) [DecidableRel G.Adj] (L T : Finset V) (v : V) :=
  T ⊆ highs G L ∧ G.IsNClique 3 T ∧ v ∈ removable G L 5 ∧ ∀ i ∈ T, G.Adj v i

theorem Projected.attach (k : Projected G L) (a : Inner.Exc (edgeFam G L) p q t v) :
    Attached G L {p,q,t} v := by
  have hi (i) (im : i ∈ ({p,q,t} : Finset V)) : i ∈ highs G L := by
    obtain ⟨h,d⟩ := a.high im
    obtain ⟨il,r⟩ := (rem_edgeFam_iff k.bad).mp h
    exact mem_highs.mpr ⟨il,r,(hdeg_edgeFam il).symm.trans d⟩
  refine ⟨fun _ => hi _,⟨?_,a.size⟩,mem_removable.mpr ((rem_edgeFam_iff k.bad).mp a.rem),
    fun _ m => (oadj_edgeFam_iff.mp (a.atLow _ m)).2.2⟩
  intro i h j u n
  exact (oadj_edgeFam_iff.mp (show OAdj (edgeFam G L) i j from ⟨n,a.clique _ h _ u n⟩)).2.2

/-- The projection only needs to certify that each common removable vertex
is alone at its high triangle and sees every other such vertex. -/
theorem Projected.stop (k : Projected G L) (s : Chains G (highs G L))
    (one : ∀ T v w, Attached G L T v → Attached G L T w → v = w)
    (join : ∀ T U v w, Attached G L T v → Attached G L U w → v ≠ w → G.Adj v w) : False := by
  obtain ⟨x,r⟩ := k.hole
  have m : Inner.Hyp (edgeFam G L) := by
    refine ⟨⟨wf_edgeFam _,fun hc => k.bad (colOn_of_hcol_edgeFam hc),
      ⟨x,(rem_edgeFam_iff k.bad).mpr (mem_removable.mp r)⟩,?_⟩,k.chain s,?_⟩
    · intro v hv
      have u := (rem_edgeFam_iff k.bad).mp hv
      rw [hdeg_edgeFam u.1]
      exact k.deg _ (mem_removable.mpr u)
    exact fun a b => one _ _ _ (k.attach a) (k.attach b)
  have cl : Inner.Cluster (edgeFam G L) := by
    intro p q t i j l a b e h n
    have ae := k.attach e
    have bh := k.attach h
    exact mem_edgeFam.mpr ⟨_,(mem_removable.mp ae.2.2.1).1,_,(mem_removable.mp bh.2.2.1).1,
      join _ _ _ _ ae bh n,rfl⟩
  obtain ⟨Q,q,c⟩ := Inner.graph m cl (by
    intro g ge
    obtain ⟨_,_,_,_,e,rfl⟩ := mem_edgeFam.mp ge
    exact card_pair e.ne)
  obtain ⟨sub,a⟩ := isNClique_of_oclique_edgeFam q c
  exact k.free Q sub a
end BK9.F

end

/-! ## Outcome -/

section
open Finset
namespace BK9.F
open Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L T W S E C : Finset V} {p q t v : V}

/-- A reference triple, and a tracked triple outside the projected graph.
The last condition excludes only the two-extra case with a removable
common vertex in the projection. -/
def Settled (G : SimpleGraph V) [DecidableRel G.Adj] (L T : Finset V) : Prop :=
  ∃ S W, Label G T S ∧ Label G W S ∧ Disjoint L W ∧
    (∀ v ∈ removable G L 5, (∀ i ∈ T, G.Adj v i) → S.card ≤ 7)

omit [Fintype V] in
theorem Attached.sub (h : Attached G L T v) : T ⊆ L := fun _ m => (mem_highs.mp (h.1 m)).1

omit [Fintype V] in
theorem Attached.out (h : Attached G L T v) : v ∉ T := fun i => (h.2.2.2 v i).ne rfl

theorem Attached.unite (h : Attached G L T v) (a : Label G T S) (b : Label G W S)
    (d : Disjoint L W) (n : S.card ≤ 7) : v ∉ T ∪ W ∧ S = insert v (T ∪ W) := by
  have six : (T ∪ W).card = 6 := by
    rw [card_union_of_disjoint (d.mono_left h.sub),a.three.card_eq,b.three.card_eq]
  have sub := union_subset a.sub b.sub
  have off : v ∉ T ∪ W := by
    simp [h.out,disjoint_left.mp d (mem_removable.mp h.2.2.1).1]
  have inS := a.common (six ▸ card_le_card sub) h.2.2.2
  exact ⟨off,(eq_of_subset_of_card_le (insert_subset inS sub)
    (by rw [card_insert_of_notMem off,six]; exact n)).symm⟩

theorem Settled.result (s : Settled G L T) (m : Minimum G) (neg : ¬ Alternative G)
    (h : Attached G L T v) :
    G.degree v = 8 ∧ ∀ w, Attached G L T w → v = w := by
  obtain ⟨S,W,a,b,d,u⟩ := s
  have n := u v h.2.2.1 h.2.2.2
  obtain ⟨off,eq⟩ := h.unite a b d n
  refine ⟨(one_extra m neg a b (d.mono_left h.sub) off eq).2.2.2,?_⟩
  intro w h'
  obtain ⟨z,f⟩ := h'.unite a b d n
  have wm : w ∈ S := by rw [f]; simp
  rw [eq] at wm
  exact ((mem_insert.mp wm).resolve_right z).symm

/-- Cover of high positions by charged paths and separated labelled triples. -/
structure Cover (G : SimpleGraph V) [DecidableRel G.Adj] (L C : Finset V) : Prop where
  paths : Paths G C
  sub : C ⊆ highs G L
  ref : ∀ x ∈ highs G L, x ∉ C → ∃ T, G.IsNClique 3 T ∧ x ∈ T ∧ Disjoint T C ∧
    (∀ i ∈ T, ∀ j ∈ highs G L, G.Adj i j → j ∈ T) ∧
    (T ⊆ highs G L → Settled G L T)

theorem Cover.chains (h : Cover G L C) : Chains G (highs G L) := by
  constructor
  · intro x hx
    by_cases xc : x ∈ C
    · have sub : anchors G (highs G L) x ⊆ anchors G C x := by
        intro j jm
        obtain ⟨jv,e⟩ := mem_anchors.mp jm
        refine mem_anchors.mpr ⟨?_,e⟩
        by_contra n
        obtain ⟨T,_,jt,d,k,_⟩ := h.ref j jv n
        exact disjoint_left.mp d (k j jt x hx e.symm) xc
      exact (card_le_card sub).trans (h.paths.1 x xc)
    obtain ⟨T,t,xt,_,k,_⟩ := h.ref x hx xc
    exact (three_bound t xt (k _ xt)).1
  intro Q sub ne big
  have off : ¬ Q ⊆ C := by
    intro v
    obtain ⟨x,hx,d⟩ := h.paths.2 Q v ne
    have := big x hx
    omega
  obtain ⟨x,xq,n⟩ := not_subset.mp off
  obtain ⟨T,t,xt,_,k,_⟩ := h.ref x (sub xq) n
  exact ⟨T,(three_bound t xt (fun j m => k _ xt j (sub m))).2 xq (big x xq),t⟩

theorem Cover.settled (h : Cover G L C) (a : Attached G L T v) : Settled G L T := by
  have k := a.2.1
  have off : ¬ T ⊆ C := fun u => h.paths.no_clique u k.card_eq.ge (fun _ i _ j => k.isClique i j)
  obtain ⟨x,m,n⟩ := not_subset.mp off
  obtain ⟨Q,r,xq,_,closed,e⟩ := h.ref x (a.1 m) n
  have eq : T = Q := by
    refine eq_of_subset_of_card_le ?_ (by rw [k.card_eq,r.card_eq])
    intro i im
    by_cases xi : x = i
    · exact xi ▸ xq
    exact closed _ xq i (a.1 im) (k.isClique m im xi)
  subst T
  exact e a.1

/-- The only step using the edge tie in the final projection. -/
theorem Cover.alt (m : Mule G) (p : Projected G L) (h : Cover G L C) : Alternative G := by
  by_contra neg
  have aux (T) (v) (a : Attached G L T v) :=
    (h.settled a).result (minimum_of_mule m) neg a
  exact p.stop h.chains (fun T v w a => (aux T v a).2 w)
    (fun _ _ _ _ a b => m.low_adj (aux _ _ a).1 (aux _ _ b).1)

/-- The outstanding C067–068 construction. -/
def Construction : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Mule G → ¬ Alternative G →
    ∃ L C, Projected G L ∧ Cover G L C

theorem alternative_of_construction (p : Construction) (m : Mule G) : Alternative G := by
  by_contra neg
  obtain ⟨_,_,b,c⟩ := p V G m neg
  exact neg (c.alt m b)

theorem high_of_construction (p : Construction) (m : Mule G) :
    ∃ Q, G.IsNClique 7 Q ∧ Full G Q :=
  high_of_alternative (minimum_of_mule m) (alternative_of_construction p m)

theorem example_of_construction (p : Construction) (h : ¬ Statement) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (_ : DecidableRel H.Adj), Mule H ∧ Alternative H ∧ ∃ Q, H.IsNClique 7 Q ∧ Full H Q := by
  obtain ⟨W,i,k,H,d,m⟩ := exists_mule h
  exact ⟨W,i,k,H,d,m,alternative_of_construction p m,high_of_construction p m⟩
end BK9.F

end

/-! ## OverlapF -/

section
/- C001 via C002 and the verified Reverse.Overlap two-pair reduction. -/
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

theorem limited (g : Minimum G) (h : degIn G K p ≤ 4) (n : 7 ≤ K.card)
    (cl : CliqueOn G K) : degIn G K p ≤ 3 := by
  have off : p ∉ K := by
    intro m
    have := clique_deg (show G.IsNClique K.card K from ⟨fun _ x _ y => cl _ x _ y,rfl⟩) m
    omega
  have a : (anchors G K p).card ≤ 4 := h
  have u := card_sdiff_add_card_eq_card (show anchors G K p ⊆ K from filter_subset ..)
  obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp (show 1 < (K \ anchors G K p).card by omega)
  obtain ⟨ik,x⟩ := mem_sdiff.mp im
  obtain ⟨jk,y⟩ := mem_sdiff.mp jm
  exact three g (show G.IsNClique K.card K from ⟨fun _ a _ b => cl _ a _ b,rfl⟩)
    off ik jk ne (fun e => x (mem_anchors.mpr ⟨ik,e⟩)) (fun e => y (mem_anchors.mpr ⟨jk,e⟩))

theorem noCover (g : Minimum G) (hp : degIn G X p ≤ 4) (hq : degIn G X q ≤ 4)
    (s : K ⊆ nb G X {p,q}) (n : 7 ≤ K.card) (cl : CliqueOn G K) : False := by
  have sub : K ⊆ X := by
    intro i m
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (s m)
    exact (mem_anchors.mp h).1
  have b : K ⊆ nb G K {p,q} := by
    intro i m
    obtain ⟨j,jm,h⟩ := mem_biUnion.mp (s m)
    exact mem_biUnion.mpr ⟨j,jm,mem_anchors.mpr ⟨m,(mem_anchors.mp h).2⟩⟩
  have l := (card_le_card b).trans nb_pair_le
  have := limited g ((degIn_mono sub p).trans hp) n cl
  have := limited g ((degIn_mono sub q).trans hq) n cl
  omega

theorem forbid (g : Minimum G) (fs : F ⊆ U) (fl : 2 ≤ F.card)
    (many : ∀ v ∈ U, 5 ≤ degIn G U v)
    (full : ∀ v ∈ F, ∀ u ∈ U \ F, G.Adj v u)
    (hp : p ∈ U \ F) (hq : q ∈ U \ F) (hr : r ∈ U \ F) (hs : s ∈ U \ F)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (rq : r ≠ q) (qs : q ≠ s) (rs : r ≠ s) : False := by
  let P : Finset V := {p,q} ∪ ({r,s} : Finset V)
  let R := (univ \ U) ∪ P
  let D := (U \ F) \ P
  have pu : P ⊆ U \ F := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hr (singleton_subset_iff.mpr hs))
  have a : {p,q} ⊆ R := subset_union_left.trans subset_union_right
  have b : {r,s} ⊆ R := subset_union_right.trans subset_union_right
  have bound : ∀ x ∈ U \ F, degIn G (R \ P) x ≤ 4 := by
    intro x hx
    have hl := many x (mem_sdiff.mp hx).1
    have o := deg_compl g.childMinimal U x
    refine (degIn_mono ?_ x).trans (show degIn G (univ \ U) x ≤ 4 by omega)
    intro u hu
    exact (mem_union.mp (mem_sdiff.mp hu).1).resolve_right (mem_sdiff.mp hu).2
  obtain ⟨c,hc,cp,cr⟩ := merge_sharp g.childMinimal G (fun _ _ e => e)
    a b (by simp [pr.symm,ps.symm,rq,qs.symm]) (indep_pair npq) (indep_pair nrs)
    (Or.inr (by rw [card_pair pq])) (fun v _ _ _ => (degIn_le_degree _ _).trans (g.degree_le v))
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hp) (bound _ hq))) 1)
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hr) (bound _ hs))) 1)
    (fun K _ n cl => g.cliqueFree K ⟨fun _ x _ y => cl _ x _ y,n⟩)
    (fun _ sub n => noCover g (bound _ hp) (bound _ hq) sub (by omega))
    (fun _ sub n => noCover g (bound _ hr) (bound _ hs) sub (by omega))
    (fun _ sub _ n => noCover g (bound _ hp) (bound _ hq) sub (by omega))
  have eq : R ∪ D = univ \ F := by
    ext v
    simp only [R,D,mem_union,mem_sdiff,mem_univ,true_and]
    have : v ∈ P → v ∈ U ∧ v ∉ F := fun h => mem_sdiff.mp (pu h)
    have : v ∈ F → v ∈ U := fun h => fs h
    tauto
  have dj : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨e,m⟩ := mem_sdiff.mp hv
    exact (mem_sdiff.mp ((mem_union.mp h).resolve_right m)).2 (mem_sdiff.mp e).1
  obtain ⟨w,e,hw⟩ := extend_greedy hc dj (by
    intro v hv
    have l := le_degIn_of_subset (G := G) (v := v) (Subset.refl F)
      (fun u hu => (full u hu v (mem_sdiff.mp hv).1).symm)
    have := deg_compl g.childMinimal F v
    rw [eq]
    omega)
  have pp := a (mem_insert_self ..)
  have qq := a (mem_insert_of_mem (mem_singleton_self ..))
  have rr := b (mem_insert_self ..)
  have ss := b (mem_insert_of_mem (mem_singleton_self ..))
  obtain ⟨w',_,hw'⟩ := extend_pairs (D := F) g hw (by rw [eq]; exact disjoint_sdiff)
    (mem_union_left _ pp) (mem_union_left _ rr) (mem_union_left _ qq) (mem_union_left _ ss)
    pq ps rq rs qs (by rw [e _ pp,e _ qq]; exact cp _ (by simp) _ (by simp))
    (by rw [e _ rr,e _ ss]; exact cr _ (by simp) _ (by simp))
    (fun v hv => ⟨full _ hv _ hq,full _ hv _ hs,full _ hv _ hp,full _ hv _ hr⟩)
  rw [eq,sdiff_union_of_subset (subset_univ F)] at hw'
  exact no_good g.childMinimal hw'

end BK9.F.Parts

end

/-! ## Four -/

section
open Finset
namespace BK9.F.Parts
open Hyper Reverse MuleLists MuleLemmas K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

theorem small (g : Minimum G) (s : F ⊆ U) (n : 3 ≤ F.card)
    (all : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u) : U.card ≤ 8 := by
  obtain ⟨a,b,c,x,y,z,ab,ac,bc⟩ := two_lt_card_iff.mp n
  let S : Finset V := {a,b,c}
  have sub : S ⊆ U := insert_subset (s x) (pair_subset_of_mem (s y) (s z))
  have t := g.childMinimal.noSix a b c (all a x b (s y) ab.symm) (all a x c (s z) ac.symm)
    (all b y c (s z) bc.symm) (U \ S) (by
      intro i m
      obtain ⟨im,k⟩ := mem_sdiff.mp m
      simp only [S,mem_insert,mem_singleton,not_or] at k
      exact ⟨(all _ x _ im k.1).symm,(all _ y _ im k.2.1).symm,(all _ z _ im k.2.2).symm⟩)
  have := card_sdiff_add_card_eq_card sub
  have sz : S.card = 3 := by simp [S,ab,ac,bc]
  omega

theorem miss (g : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (lo : 2 ≤ (A ∩ B).card) (hi : (A ∩ B).card < 4) (p) (h : p ∈ A \ B) :
    ∃ q ∈ B \ A, ¬ G.Adj p q := by
  by_contra! n
  obtain ⟨pa,pb⟩ := mem_sdiff.mp h
  have sub : insert p (A ∩ B) ⊆ A ∪ B := insert_subset (mem_union_left _ pa)
    (inter_subset_left.trans subset_union_left)
  have bd := small g sub (by rw [card_insert_of_notMem (by simp [pb])];omega) (by
    intro v hv u hu ne
    rcases mem_insert.mp hv with rfl|m
    · by_cases i : u ∈ A
      · exact a.isClique pa i ne.symm
      exact n _ (mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left i,i⟩)
    obtain ⟨i,j⟩ := mem_inter.mp m
    exact (mem_union.mp hu).elim (fun k => a.isClique i k ne.symm) (fun k => b.isClique j k ne.symm))
  have := card_union_add_card_inter A B
  rw [a.card_eq,b.card_eq] at this
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_pairs (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (i : ∀ p ∈ A \ B, ∃ q ∈ B \ A, ¬ G.Adj p q) (j : ∀ q ∈ B \ A, ∃ p ∈ A \ B, ¬ G.Adj q p)
    (l : 2 ≤ (A \ B).card) :
    ∃ p ∈ A \ B, ∃ r ∈ A \ B, ∃ q ∈ B \ A, ∃ s ∈ B \ A,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp l
  obtain ⟨q,hq,n⟩ := i p hp
  obtain ⟨s,hs,m⟩ := i r hr
  by_cases dif : q ≠ s
  · exact ⟨p,hp,r,hr,q,hq,s,hs,ne,dif,n,m⟩
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  have := card_sdiff_add_card_inter A B
  have := a.card_eq
  have := b.card_eq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((B \ A).erase q).card by
    rw [card_erase_of_mem hq]; omega)
  obtain ⟨wq,ww⟩ := mem_erase.mp hw
  obtain ⟨t,ht,d⟩ := j w ww
  by_cases e : p = t
  · subst t
    exact ⟨p,hp,r,hr,w,ww,s,hs,ne,by grind,fun h => d h.symm,m⟩
  exact ⟨p,hp,t,ht,q,hq,w,ww,e,wq.symm,n,fun h => d h.symm⟩

theorem four (g : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Hit A B) : 4 ≤ (A ∩ B).card := by
  let F := A ∩ B
  let U := A ∪ B
  have full : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u := by
    intro v hv u hu ne
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    exact (mem_union.mp hu).elim (fun ua => a.isClique va ua ne.symm)
      (fun ub => b.isClique vb ub ne.symm)
  have fs : F ⊆ U := inter_subset_left.trans subset_union_left
  obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp h
  have hv : v ∈ F := mem_inter.mpr ⟨va,vb⟩
  have e := (le_degIn_of_subset (G := G) (v := v) (erase_subset v U)
    (fun u hu => full v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1)).trans
      ((degIn_le_degree _ _).trans (g.degree_le v))
  rw [card_erase_of_mem (fs hv)] at e
  have c : U.card + F.card = A.card + B.card := card_union_add_card_inter ..
  rw [a.card_eq,b.card_eq] at c
  change 4 ≤ F.card
  by_contra! l
  have split : (A \ B).card + F.card = 6 :=
    (card_sdiff_add_card_inter A B).trans a.card_eq
  obtain ⟨p,hp,r,hr,q,hq,s,hs,pr,qs,n,m⟩ := cross_pairs a b
    (miss g a b (by change 2 ≤ F.card; omega) l)
    (miss g b a (by rw [inter_comm]; change 2 ≤ F.card; omega) (by rw [inter_comm]; exact l))
    (by omega)
  have u : A \ B ⊆ U \ F := by intro x; simp [U,F]; tauto
  have w : B \ A ⊆ U \ F := by intro x; simp [U,F]; tauto
  have ne : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    rintro x hx _ hy rfl
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine forbid g fs (by omega) ?_ ?_ (u hp) (w hq) (u hr) (w hs) n m
    (ne _ hp _ hq) pr (ne _ hp _ hs) (ne _ hr _ hq) qs (ne _ hr _ hs)
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact le_trans (show 5 ≤ degIn G A x by have := clique_deg a ha; omega)
        (degIn_mono subset_union_left _)
    · exact le_trans (show 5 ≤ degIn G B x by have := clique_deg b hb; omega)
        (degIn_mono subset_union_right _)
  · intro x hx y hy
    exact full x hx y (mem_sdiff.mp hy).1 (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)

theorem connected (g : Minimum G) : Reverse.Parts G := by
  intro A B C a b c h i d
  have u : A ∩ B ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have e := card_le_card u
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_right d),b.card_eq] at e
  have := four g a b h
  have := four g b c i
  omega

end BK9.F.Parts

end

/-! ## District -/

section
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

/-- The part of a six-clique A consists of A and all vertices in
six-cliques intersecting A. -/
noncomputable def part (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical exact univ.filter fun x => ∃ B, G.IsNClique 6 B ∧ Hit B A ∧ x ∈ B

omit [DecidableRel G.Adj] in
@[simp] theorem mem_part : p ∈ part G A ↔ ∃ B, G.IsNClique 6 B ∧ Hit B A ∧ p ∈ B := by
  classical
  simp [part]

omit [DecidableRel G.Adj] in
theorem self (a : G.IsNClique 6 A) : A ⊆ part G A :=
  fun _ h => mem_part.mpr ⟨A,a,fun d => disjoint_left.mp d h h,h⟩

theorem part_eq (m : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Hit A B) : part G A = part G B := by
  ext i
  rw [mem_part,mem_part]
  exact ⟨fun ⟨C,c,t,k⟩ => ⟨C,c,connected m _ _ _ c a b t h,k⟩,
    fun ⟨C,c,t,k⟩ => ⟨C,c,connected m _ _ _ c b a t (fun d => h d.symm),k⟩⟩

theorem disjoint (m : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Disjoint A B) : Disjoint (part G A) (part G B) := by
  intro S i j p hp
  obtain ⟨C,c,x,y⟩ := mem_part.mp (i hp)
  obtain ⟨D,d,k,l⟩ := mem_part.mp (j hp)
  have r := connected m _ _ _ c d b (fun e => disjoint_left.mp e y l) k
  exact (connected m _ _ _ a c b (fun e => x e.symm) r h).elim

theorem fourIn (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    4 ≤ degIn G A p := by
  by_cases u : p ∈ A
  · have := clique_deg a u; omega
  obtain ⟨B,b,h,k⟩ := mem_part.mp i
  exact (four m b a h).trans (le_degIn_of_subset inter_subset_right
    (fun x hx => b.isClique k (mem_inter.mp hx).1 (fun e => u (e ▸ (mem_inter.mp hx).2))))

theorem atMostOne (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    (A \ anchors G A p).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨xq,n⟩ := mem_sdiff.mp hx
  obtain ⟨yq,k⟩ := mem_sdiff.mp hy
  have nx : ¬ G.Adj p x := fun e => n (mem_anchors.mpr ⟨xq,e⟩)
  have ny : ¬ G.Adj p y := fun e => k (mem_anchors.mpr ⟨yq,e⟩)
  by_cases pq : p ∈ A
  · exact (by_contra fun ex => nx (a.isClique pq xq ex) : p = x).symm.trans
      (by_contra fun ey => ny (a.isClique pq yq ey))
  exact by_contra fun ne => not_lt_of_ge (three m a pq xq yq ne nx ny) (fourIn m a i)

theorem inside (a : G.IsNClique 6 A) (h : 5 ≤ degIn G A p) : p ∈ part G A := by
  by_cases pa : p ∈ A
  · exact self a pa
  obtain ⟨S,s,n⟩ := exists_subset_card_eq (show 5 ≤ (anchors G A p).card from h)
  have sub : S ⊆ A := fun _ m => (mem_anchors.mp (s m)).1
  have b : G.IsNClique 5 S := ⟨fun _ i _ j => a.isClique (sub i) (sub j),n⟩
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < S.card by omega)
  exact mem_part.mpr ⟨_,b.insert (fun _ h => (mem_anchors.mp (s h)).2),
    fun d => disjoint_left.mp d (mem_insert_of_mem im) (sub im),mem_insert_self ..⟩

theorem five (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    5 ≤ degIn G A p := by
  have t := card_sdiff_add_card_eq_card (show anchors G A p ⊆ A from filter_subset ..)
  have := atMostOne m a i
  rw [a.card_eq] at t
  unfold degIn
  omega

theorem size (m : Minimum G) (a : G.IsNClique 6 A) : (part G A).card ≤ 8 := by
  have s := self a
  have l := card_sdiff_add_card_eq_card s
  rw [a.card_eq] at l
  by_contra! big
  obtain ⟨p,q,r,ip,iq,ir,pq,pr,qr⟩ := two_lt_card_iff.mp
    (show 2 < (part G A \ A).card by omega)
  let T : Finset V := {p,q,r}
  have ds : Disjoint T A := disjoint_insert_left.mpr ⟨(mem_sdiff.mp ip).2,
    disjoint_insert_left.mpr ⟨(mem_sdiff.mp iq).2,disjoint_singleton_left.mpr (mem_sdiff.mp ir).2⟩⟩
  let M (x) := A \ anchors G A x
  let P := M p ∪ M q ∪ M r
  have cap : P.card ≤ 3 := by
    have h (x) (k : x ∈ part G A \ A) : (M x).card ≤ 1 := atMostOne m a (mem_sdiff.mp k).1
    exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (h p ip) (h q iq))) (h r ir))
  have count := le_card_sdiff P A
  rw [a.card_eq] at count
  have h := small m (F := A \ P) (U := T ∪ A)
    ((sdiff_subset).trans subset_union_right) (by omega) (by
      intro v vm u um uv
      obtain ⟨va,vp⟩ := mem_sdiff.mp vm
      rcases mem_union.mp um with t|k
      · simp only [T,mem_insert,mem_singleton] at t
        have z (x) (h : M x ⊆ P) : G.Adj v x := by
          by_contra ne
          exact vp (h (mem_sdiff.mpr ⟨va,fun k => ne (mem_anchors.mp k).2.symm⟩))
        rcases t with rfl|rfl|rfl
        · exact z _ (subset_union_left.trans subset_union_left)
        · exact z _ (subset_union_right.trans subset_union_left)
        exact z _ subset_union_right
      exact a.isClique va k uv.symm)
  rw [card_union_of_disjoint ds,show T.card = 3 by simp [T,pq,pr,qr],a.card_eq] at h
  omega
end BK9.F.Parts

end

/-! ## Key -/

section
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

def Key (G : SimpleGraph V) (X : Finset V) (p : V) := ∀ q ∈ X, q ≠ p → G.Adj q p

theorem completeFour (m : Minimum G) (a : G.IsNClique 6 A)
    (pa : p ∈ A) (qa : q ∈ A) (pq : p ≠ q)
    (i : r ∈ part G A) (j : s ∈ part G A) (h : ¬ G.Adj p r) (k : ¬ G.Adj q s)
    (rp : r ≠ p) (sq : s ≠ q) : False := by
  have ra : r ∉ A := fun e => h (a.isClique pa e rp.symm)
  have sa : s ∉ A := fun e => k (a.isClique qa e sq.symm)
  have all (u) (ui : u ∈ part G A) (x) (xa : x ∈ A) (n : ¬ G.Adj x u)
      (y) (ya : y ∈ A) (yx : y ≠ x) : G.Adj y u := by
    by_contra z
    exact yx (card_le_one.mp (atMostOne m a ui)
      y (mem_sdiff.mpr ⟨ya,fun t => z (mem_anchors.mp t).2.symm⟩)
      x (mem_sdiff.mpr ⟨xa,fun t => n (mem_anchors.mp t).2.symm⟩))
  have rs : r ≠ s := fun e => k (e ▸ all _ i _ pa h _ qa pq.symm)
  let D := A \ {p,q}
  let U := insert r (insert s A)
  have as : A ⊆ U := (subset_insert ..).trans (subset_insert ..)
  have fs : D ⊆ U := sdiff_subset.trans as
  have fl : D.card = 4 := by
    have e := card_sdiff_add_card_eq_card (pair_subset_of_mem pa qa)
    rw [card_pair pq,a.card_eq] at e
    unfold D
    omega
  have full (x) (xd : x ∈ D) (y) (yu : y ∈ U \ D) : G.Adj x y := by
    obtain ⟨xa,xn⟩ := mem_sdiff.mp xd
    simp only [mem_insert,mem_singleton,not_or] at xn
    have ne : x ≠ y := fun z => (mem_sdiff.mp yu).2 (z ▸ xd)
    rcases mem_insert.mp (mem_sdiff.mp yu).1 with rfl|m
    · exact all _ i _ pa h _ xa xn.1
    rcases mem_insert.mp m with rfl|l
    · exact all _ j _ qa k _ xa xn.2
    exact a.isClique xa l ne
  have many (y) (ym : y ∈ U) : 5 ≤ degIn G U y := by
    apply le_trans _ (degIn_mono as y)
    rcases mem_insert.mp ym with rfl|n
    · exact five m a i
    rcases mem_insert.mp n with rfl|ya
    · exact five m a j
    have := clique_deg a ya; omega
  exact forbid m fs (by omega) many full
    (show p ∈ U \ D by simp [D,U,pa]) (show r ∈ U \ D by simp [D,U,ra])
    (show q ∈ U \ D by simp [D,U,qa]) (show s ∈ U \ D by simp [D,U,sa])
    h k rp.symm pq (fun e => sa (e ▸ pa)) (fun e => ra (e ▸ qa)) rs sq.symm

theorem unique (m : Minimum G) (a : G.IsNClique 6 A) (pA : p ∈ A) (qA : q ∈ A)
    (n : ¬ Key G (part G A) p) (k : ¬ Key G (part G A) q) : p = q := by
  unfold Key at n k
  push Not at n k
  obtain ⟨r,i,rp,h⟩ := n
  obtain ⟨s,j,sq,z⟩ := k
  exact by_contra fun ne => completeFour m a pA qA ne i j
    (fun e => h e.symm) (fun e => z e.symm) rp sq

theorem together (m : Minimum G) (a : G.IsNClique 6 A) (ip : p ∈ part G A)
    (iq : q ∈ part G A) (e : G.Adj p q) :
    ∃ B, G.IsNClique 6 B ∧ part G B = part G A ∧ p ∈ B ∧ q ∈ B := by
  obtain ⟨R,r,t,k⟩ := mem_part.mp ip
  have eq := part_eq m r a t
  by_cases qr : q ∈ R
  · exact ⟨R,r,eq,k,qr⟩
  have u := five m r (eq.symm ▸ iq)
  have pm : p ∈ anchors G R q := mem_anchors.mpr ⟨k,e.symm⟩
  obtain ⟨Z,s,n⟩ := exists_subset_card_eq (show 4 ≤ ((anchors G R q).erase p).card by
    rw [card_erase_of_mem pm]; unfold degIn at u; omega)
  have sub : insert p Z ⊆ anchors G R q := insert_subset pm (s.trans (erase_subset ..))
  have rs : insert p Z ⊆ R := sub.trans (filter_subset ..)
  have cl : G.IsNClique 5 (insert p Z) := ⟨fun _ i _ j => r.isClique (rs i) (rs j),
    by rw [card_insert_of_notMem (fun h => (mem_erase.mp (s h)).1 rfl),n]⟩
  have b := cl.insert (fun _ i => (mem_anchors.mp (sub i)).2)
  have z : p ∈ insert q (insert p Z) := by simp
  exact ⟨_,b,(part_eq m b r (fun d => disjoint_left.mp d z k)).trans eq,z,mem_insert_self ..⟩

theorem independent (m : Minimum G) (a : G.IsNClique 6 A) (ip : p ∈ part G A)
    (iq : q ∈ part G A) (n : ¬ Key G (part G A) p) (k : ¬ Key G (part G A) q) :
    ¬ G.Adj p q := by
  intro e
  obtain ⟨_,b,eq,h,j⟩ := together m a ip iq e
  rw [← eq] at n k
  exact e.ne (unique m b h j n k)

end BK9.F.Parts

end

/-! ## Piece -/

section
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B X Y D P : Finset V} {p q : V}

def Piece (G : SimpleGraph V) (X : Finset V) := ∃ A, G.IsNClique 6 A ∧ X = part G A
noncomputable def keys (G : SimpleGraph V) (X : Finset V) : Finset V :=
  by classical exact X.filter (Key G X)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_keys : p ∈ keys G X ↔ p ∈ X ∧ Key G X p := by
  classical exact mem_filter

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem keys_clique (G : SimpleGraph V) (X : Finset V) : CliqueOn G (keys G X) :=
  fun _ m _ h n => (mem_keys.mp h).2 _ (mem_keys.mp m).1 n

namespace Piece

omit [DecidableRel G.Adj] in
theorem six (u : Piece G X) : ∃ A ⊆ X, G.IsNClique 6 A := by
  obtain ⟨A,a,rfl⟩ := u
  exact ⟨A,self a,a⟩

theorem same (u : Piece G X) (v : Piece G Y) (m : Minimum G) (h : Hit X Y) : X = Y := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨B,b,rfl⟩ := v
  exact part_eq m a b fun d => h (disjoint m a b d)

theorem six_eq (u : Piece G X) (m : Minimum G) (a : G.IsNClique 6 A)
    (h : Hit A X) : part G A = X :=
  (show Piece G (part G A) from ⟨_,a,rfl⟩).same u m (fun d => h (d.mono_left (self a)))

theorem size (u : Piece G X) (m : Minimum G) : X.card ≤ 8 := by
  obtain ⟨_,a,rfl⟩ := u
  exact Parts.size m a

theorem tips (u : Piece G X) (m : Minimum G) (i : p ∈ X) (j : q ∈ X)
    (a : ¬ Key G X p) (b : ¬ Key G X q) : ¬ G.Adj p q := by
  obtain ⟨_,h,rfl⟩ := u
  exact independent m h i j a b

theorem one (u : Piece G X) (m : Minimum G) (sub : A ⊆ X) (k : CliqueOn G A) :
    (A \ keys G X).card ≤ 1 := by
  apply card_le_one.mpr
  intro i im j jm
  obtain ⟨ia,it⟩ := mem_sdiff.mp im
  obtain ⟨ja,jt⟩ := mem_sdiff.mp jm
  exact by_contra fun ne => u.tips m (sub ia) (sub ja)
    (fun h => it (mem_keys.mpr ⟨sub ia,h⟩)) (fun h => jt (mem_keys.mpr ⟨sub ja,h⟩)) (k _ ia _ ja ne)

theorem key_count (u : Piece G X) (m : Minimum G) : 5 ≤ (keys G X).card := by
  obtain ⟨A,s,h⟩ := u.six
  have := u.one m s (fun _ x _ y => h.isClique x y)
  have j := le_card_sdiff (keys G X) A
  rw [h.card_eq] at j
  omega

omit [DecidableRel G.Adj] in
theorem two_tips (_u : Piece G X) (h : p ∈ X) (n : ¬ Key G X p) :
    2 ≤ (X \ keys G X).card := by
  unfold Key at n
  push Not at n
  obtain ⟨q,m,k,t⟩ := n
  exact one_lt_card.mpr ⟨q,mem_sdiff.mpr ⟨m,fun b => t ((mem_keys.mp b).2 _ h k.symm).symm⟩,
    p,mem_sdiff.mpr ⟨h,fun b => t ((mem_keys.mp b).2 _ m k)⟩,k⟩

theorem five_meet (u : Piece G X) (m : Minimum G) (a : G.IsNClique 6 A)
    (h : Hit A X) (p) (i : p ∈ X) : 5 ≤ degIn G A p :=
  five m a ((u.six_eq m a h).symm ▸ i)

theorem trace (u : Piece G X) (m : Minimum G) (c : G.IsNClique 5 P)
    (s : P ⊆ X) : ∃ A, G.IsNClique 6 A ∧ P ⊆ A ∧ part G A = X := by
  have miss : ∃ p ∈ X, p ∉ P ∧ ∀ i ∈ P, G.Adj p i := by
    by_cases all : keys G X ⊆ P
    · have eq := eq_of_subset_of_card_le all (by rw [c.card_eq];exact u.key_count m)
      obtain ⟨A,t,a⟩ := u.six
      obtain ⟨p,pa,off⟩ := exists_mem_notMem_of_card_lt_card (show P.card < A.card by
        rw [c.card_eq,a.card_eq];decide)
      refine ⟨p,t pa,off,?_⟩
      intro i h
      exact (mem_keys.mp (eq.symm ▸ h)).2 _ (t pa) (fun e => off (e ▸ h))
    obtain ⟨p,k,n⟩ := not_subset.mp all
    exact ⟨p,(mem_keys.mp k).1,n,fun i h => ((mem_keys.mp k).2 _ (s h) (fun e => n (e ▸ h))).symm⟩
  obtain ⟨p,pm,_,k⟩ := miss
  exact ⟨_,c.insert k,subset_insert ..,u.six_eq m (c.insert k)
    (fun d => disjoint_left.mp d (mem_insert_self ..) pm)⟩

end Piece

theorem node_iff (m : Minimum G) :
    Node G D P ↔ G.IsNClique 5 P ∧ ∃ X, Piece G X ∧ X ∩ D = P := by
  constructor
  · rintro ⟨d,c,A,a,b,k⟩
    refine ⟨c,_,⟨A,a,rfl⟩,Subset.antisymm ?_ (subset_inter (b.trans (self a)) d)⟩
    intro i h
    obtain ⟨p,t⟩ := mem_inter.mp h
    obtain ⟨_,z,x,l⟩ := mem_part.mp p
    exact k _ z x (mem_inter.mpr ⟨l,t⟩)
  rintro ⟨c,X,u,rfl⟩
  obtain ⟨A,a,s,eq⟩ := u.trace m c inter_subset_left
  refine ⟨inter_subset_right,c,A,a,s,?_⟩
  intro B b h i j
  obtain ⟨k,l⟩ := mem_inter.mp j
  exact mem_inter.mpr ⟨eq ▸ mem_part.mpr ⟨B,b,h,k⟩,l⟩

end BK9.F.Parts

end
