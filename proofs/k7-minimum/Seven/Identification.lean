import Seven.Contact

/-! Filling a triangle after its common neighbours have received repeated colours. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem fill (hM : Hyp E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    {Q P : Finset V} (sz : Q.card = 3) (dj : Disjoint Q P)
    (adj : ∀ u ∈ Q, ∀ v ∈ Q ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ Q, Rem E 5 u) (low : ∃ u ∈ Q, hdeg E u = 5)
    {c : V → ℕ} (hc1 : ∀ v, c v < 5) (rep : (P.image c).card < P.card)
    (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 := by
  have bound (u) (hu : u ∈ Q) : 8 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    have sub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
    have l := card_sdiff_add_card_eq_card sub
    rw [card_range] at l
    have h : blockedAt E₁ Q c u ⊆ P.image c ∪ ((qrest E (Q ∪ P) u).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      by_cases t : Disjoint e P
      · apply mem_union_right
        obtain ⟨hp1,hp2⟩ := pick_spec (hM.wf _ (h₁ he)) (mem_of_inter_eq heQ)
        refine mem_image.mpr ⟨e,mem_qrest_of_inter (h₁ he) ?_,hall _ hp1 hp2⟩
        rw [inter_union_distrib_left,heQ,disjoint_iff_inter_eq_empty.mp t,union_empty]
      · obtain ⟨v,m,n⟩ := not_disjoint_iff.mp t
        exact mem_union_left _ (mem_image.mpr ⟨v,n,hall v m (fun e => disjoint_left.mp dj hu (e ▸ n))⟩)
    have a := (card_le_card h).trans (card_union_le _ _)
    have b := card_image_le (s := qrest E (Q ∪ P) u) (f := fun e => c (pick u e))
    have d := rest_card (mem_union_left P hu) (adj u hu)
    rw [card_union_of_disjoint dj] at d
    omega
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K hK
    have hle := card_le_card hK
    have one (u) (hu : u ∈ K) := (bound _ (hK hu)).trans (Nat.add_le_add_right
      (card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)) _)
    by_cases e : Q.card ≤ K.card
    · obtain ⟨u,m,n⟩ := low
      have := one u (by rw [eq_of_subset_of_card_le hK e]; exact m)
      omega
    rcases K.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp
    have := one _ hu
    have := hM.deg6 _ (rem u (hK hu))
    omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

end BK9.Branch

/-! Three independent terminals. Charge each external edge to one outside colour, even when it meets two terminals. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem triple (hM : Hyp E) (sz : T.card = 3) (ps : P.card = 3) (dj : Disjoint T P)
    (adj : ∀ u ∈ T, ∀ v ∈ T ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ T, Rem E 5 u ∧ hdeg E u = 5) (rp : ∀ u ∈ P, Rem E 5 u)
    (ind : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ({u,v} : Finset V) ∉ E) : False := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨c,hc,ok⟩ := (rem _ ht).1
  let f (e : Finset V) := if h : (e \ P).Nonempty then h.choose else t
  let A (u) := E.filter fun e => u ∈ e ∧ Disjoint e T
  let L (u) := range 5 \ (A u).image fun e => c (f e)
  have size (u) (hu : u ∈ P) : 2 ≤ (L u).card := by
    have h := card_avoid_add_le (disjoint_right.mp dj hu) (E := E) (by
      intro l hl
      rw [pair_comm]
      exact adj l hl u (mem_union_right _ hu) (fun eq => disjoint_right.mp dj hu (eq ▸ hl)))
    have a : (A u).card ≤ 3 := by
      have := hM.deg6 _ (rp _ hu)
      unfold A
      omega
    have b := card_sdiff_add_card_inter (range 5) ((A u).image fun e => c (f e))
    rw [card_range] at b
    have d : (range 5 ∩ ((A u).image fun e => c (f e))).card ≤ (A u).card :=
      (card_le_card inter_subset_right).trans card_image_le
    unfold L
    omega
  have share : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∃ z ∈ L a, z ∈ L b := by
    by_contra no
    have d : (P : Set V).PairwiseDisjoint L := by
      intro a ha b hb ab
      exact disjoint_left.mpr fun z hz hz' => no ⟨a,ha,b,hb,ab,z,hz,hz'⟩
    have s : P.biUnion L ⊆ range 5 := by
      intro z hz
      obtain ⟨u,_,m⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp m).1
    have l := card_le_card s
    rw [card_biUnion d,card_range] at l
    have k := sum_le_sum size
    simp [ps] at k
    omega
  obtain ⟨a,ha,b,hb,ab,z,za,zb⟩ := share
  obtain ⟨r,hr,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < P.card by rw [card_pair ab,ps]; decide)
  obtain ⟨d,dr,dz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset ℕ).card < (L r).card by rw [card_singleton]; exact size _ hr)
  have peq : P = {r,a,b} := by
    refine (eq_of_subset_of_card_le (insert_subset hr (insert_subset ha (singleton_subset_iff.mpr hb))) ?_).symm
    rw [card_insert_of_notMem ne, card_pair ab,ps]
  let g (i : V) := if i = r then d else if i ∈ P then z else c i
  have gr : g r = d := by simp [g]
  have ga : g a = z := by simp [g,ha,show a ≠ r from fun e => ne (by rw [← e]; simp)]
  have gb : g b = z := by simp [g,hb,show b ≠ r from fun e => ne (by rw [← e]; simp)]
  have out (u) (hu : u ∉ P) : g u = c u := by
    simp [g,hu,show u ≠ r from fun e => hu (e ▸ hr)]
  have inside (u) (hu : u ∈ P) : g u ∈ L u := by
    rw [peq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rwa [gr]
    · rwa [ga]
    · rwa [gb]
  apply hM.ncol
  refine fill hM Subset.rfl sz dj adj (fun u m => (rem u m).1) ⟨t,ht,(rem t ht).2⟩
    (c := g) ?_ ?_ ?_
  · intro u
    by_cases m : u ∈ P
    · exact mem_range.mp (mem_sdiff.mp (inside u m)).1
    rw [out u m]
    exact hc u
  · have s : P.image g ⊆ {d,z} := by
      intro i hi
      obtain ⟨u,m,rfl⟩ := mem_image.mp hi
      rw [peq,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp [gr,ga,gb]
    exact lt_of_le_of_lt ((card_le_card s).trans card_le_two) (by omega)
  intro e he hd
  by_cases n : Disjoint e P
  · obtain ⟨i,im,j,jm,ij⟩ := ok e (mem_del.mpr ⟨he,fun m => disjoint_left.mp hd m ht⟩)
    exact ⟨i,im,j,jm,by rwa [out i (disjoint_left.mp n im),out j (disjoint_left.mp n jm)]⟩
  obtain ⟨u,ue,up⟩ := not_disjoint_iff.mp n
  by_cases n : (e \ P).Nonempty
  · have m : f e ∈ e \ P := by simp only [f,dite_eq_left n]; exact n.choose_spec
    refine ⟨u,ue,f e,(mem_sdiff.mp m).1,?_⟩
    rw [out _ (mem_sdiff.mp m).2]
    exact fun eq => (mem_sdiff.mp (inside u up)).2
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ue,hd⟩,eq.symm⟩)
  have s : e ⊆ P := fun i m => by
    by_contra l
    exact n ⟨i,mem_sdiff.mpr ⟨m,l⟩⟩
  have k := hM.wf _ he
  by_cases v : e.card = 2
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp v
    exact False.elim <| ind i (s (by simp)) j (s (by simp)) ij he
  have eq := eq_of_subset_of_card_le s (by omega)
  subst e
  exact ⟨r,hr,a,ha,by rw [gr,ga]; exact fun e => dz (mem_singleton.mpr e)⟩

end BK9.Branch

/-! A triangle with two high common neighbours. Reduction to a path through a high member of the triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem no_pair (hM : Hyp E) (nk : ¬ HasK6 E) (ih : Ind E) (sz : T.card = 3)
    (cl : OClique E T) (r : ∀ u ∈ T, Rem E 5 u)
    (rx : Rem E 5 x) (ry : Rem E 5 y)
    (ex : ∀ u ∈ T, OAdj E u x) (ey : ∀ u ∈ T, OAdj E u y) (xy : OAdj E x y) : False := by
  have nx : x ∉ T := fun m => (ex _ m).1 rfl
  have ny : y ∉ T := fun m => (ey _ m).1 rfl
  apply no_five hM nk ih (Q := insert x (insert y T))
  · rw [card_insert_of_notMem (by simp [nx,xy.1]),card_insert_of_notMem ny,sz]
  · intro u hu v hv ne
    simp only [mem_insert] at hu hv
    rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
    · exact False.elim (ne rfl)
    · exact xy.2
    · exact (ex _ hv).symm.2
    · exact xy.symm.2
    · exact False.elim (ne rfl)
    · exact (ey _ hv).symm.2
    · exact (ex _ hu).2
    · exact (ey _ hu).2
    · exact cl u hu v hv ne
  · intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact rx
    · exact ry
    · exact r _ hu

structure Fork (E : Finset (Finset V)) (T : Finset V) (x y : V) : Prop where
  M : Hyp E
  nk : ¬ HasK6 E
  ih : Ind E
  sz : T.card = 3
  cl : OClique E T
  rem : ∀ u ∈ T, Rem E 5 u
  hx : High E x
  hy : High E y
  ex : ∀ u ∈ T, OAdj E u x
  ey : ∀ u ∈ T, OAdj E u y
  ne : x ≠ y

namespace Fork
variable (f : Fork E T x y)
include f

theorem nx : x ∉ T := fun m => (f.ex _ m).1 rfl
theorem ny : y ∉ T := fun m => (f.ey _ m).1 rfl
theorem miss : ({x,y} : Finset V) ∉ E := fun ed =>
  no_pair f.M f.nk f.ih f.sz f.cl f.rem f.hx.1 f.hy.1 f.ex f.ey ⟨f.ne,ed⟩

theorem low : ∃ u ∈ T, hdeg E u = 5 := by
  by_contra h
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by rw [f.sz]; decide)
  have hh (u) (m : u ∈ T) : High E u := ⟨f.rem _ m,(rem_deg f.M (f.rem _ m)).resolve_left
    (fun d => h ⟨u,m,d⟩)⟩
  exact f.M.chain.two f.hx (hh _ ma) (hh _ mb) (hh _ mc) (f.ex _ ma).symm
    (f.ex _ mb).symm (f.ex _ mc).symm ab ac bc

theorem high : ∃ h ∈ T, High E h := by
  by_contra none
  have lo (u) (m : u ∈ T) : hdeg E u = 5 :=
    (rem_deg f.M (f.rem _ m)).resolve_right fun l => none ⟨u,m,f.rem _ m,l⟩
  let Q := insert x (insert y T)
  have sz : Q.card = 5 := by
    unfold Q
    rw [card_insert_of_notMem (by simp [f.nx,f.ne]),card_insert_of_notMem f.ny,f.sz]
  have rt (u) (m : u ∈ T) : u ∈ Q := mem_insert_of_mem (mem_insert_of_mem m)
  have rem (u) (m : u ∈ Q) : Rem E 5 u := by
    simp only [Q,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact f.hx.1
    · exact f.hy.1
    · exact f.rem _ m
  have p : Patch E Q := by
    constructor
    · refine (card_le_card (t := {x,y}) ?_).trans card_le_two
      intro u m
      simp only [mem_filter,Q,mem_insert] at m
      rcases m with ⟨rfl|rfl|m,d⟩
      · simp
      · simp
      · have := lo _ m
        omega
    · intro u m l v n ne
      have t : u ∈ T := by
        simp only [Q,mem_insert] at m
        rcases m with rfl|rfl|m
        · have := f.hx.2
          omega
        · have := f.hy.2
          omega
        exact m
      simp only [Q,mem_insert] at n
      rcases n with rfl|rfl|n
      · exact (f.ex _ t).2
      · exact (f.ey _ t).2
      exact f.cl _ t _ n ne
  obtain ⟨w,e⟩ := Branch.singleton f.M f.nk f.ih sz p rem
  have wt : w ∈ tails E Q := by rw [e]; simp
  have wn := tails_notMem wt
  have wr := tails_rem f.M rem wt
  have we (u) (m : u ∈ T) : OAdj E u w :=
    ⟨fun eq => wn (eq ▸ rt u m),(b2_low f.M sz p rem e (rt u m) (lo u m)).1⟩
  let P := insert w ({x,y} : Finset V)
  have wn' : w ∉ ({x,y} : Finset V) := by
    simp only [Q,mem_insert,not_or] at wn
    simp [wn.1,wn.2.1]
  have info (v) (n : v ∈ P) : Rem E 5 v ∧ ∀ u ∈ T, OAdj E u v := by
    simp only [P,mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl
    · exact ⟨wr,we⟩
    · exact ⟨f.hx.1,f.ex⟩
    exact ⟨f.hy.1,f.ey⟩
  apply triple f.M f.sz (P := P) (by unfold P; rw [card_insert_of_notMem wn',card_pair f.ne])
    _ _ (fun u m => ⟨f.rem _ m,lo _ m⟩) (fun v n => (info _ n).1)
  · intro u m v n uv ed
    exact no_pair f.M f.nk f.ih f.sz f.cl f.rem (info _ m).1 (info _ n).1
      (info _ m).2 (info _ n).2 ⟨uv,ed⟩
  · exact disjoint_left.mpr fun u m n => ((info _ n).2 u m).1 rfl
  · intro u m v n uv
    rcases mem_union.mp n with a|a
    · exact f.cl _ m _ a uv
    exact ((info _ a).2 _ m).2

end Fork
end BK9.Branch

/-! Delete the triangle and identify its two common neighbours. We reuse the identification lemmas for four colours. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem valid : WF J := by
  intro g hg
  obtain ⟨e,he,_,rfl⟩ := mem_ident.mp hg
  by_cases d : x ∈ e ∧ y ∈ e
  · by_contra! s
    have t : e ⊆ {x,y} := by
      intro u hu
      by_cases m : u = y
      · simp [m]
      have l : u ∈ sig x y e := by
        rw [sig_of_mem d.2]
        exact mem_insert_of_mem (mem_erase.mpr ⟨m,hu⟩)
      exact mem_insert.mpr (Or.inl (card_le_one.mp (by omega : (sig x y e).card ≤ 1)
        _ l _ (p_mem_sig.mpr (Or.inl d.1))))
    have eq := eq_of_subset_of_card_le t (by rw [card_pair f.ne]; exact f.M.wf e he)
    exact f.miss (eq ▸ he)
  rw [card_sig d]
  exact f.M.wf e he

theorem lift {F : Finset (Finset V)} (sub : F ⊆ E) {g : V → ℕ} (lt : ∀ v, g v < 5)
    (ok : ∀ e ∈ F, Disjoint e T → ∃ u ∈ sig x y e, ∃ v ∈ sig x y e, g u ≠ g v) :
    HCol F 5 := by
  let d (i) := if i = y then g x else g i
  refine fill f.M sub f.sz (P := {x,y}) ?_ ?_ f.rem f.low (c := d) ?_ ?_ ?_
  · exact disjoint_right.mpr fun u m => by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl
      · exact f.nx
      exact f.ny
  · intro u m v n ne
    simp only [mem_union,mem_insert,mem_singleton] at n
    rcases n with n|rfl|rfl
    · exact f.cl _ m _ n ne
    · exact (f.ex _ m).2
    exact (f.ey _ m).2
  · intro i
    unfold d
    split <;> apply lt
  · rw [card_pair f.ne]
    simp [d,f.ne]
  · intro e he hd
    have back (i) (m : i ∈ sig x y e) : ∃ j ∈ e, d j = g i := by
      by_cases n : y ∈ e
      · rw [sig_of_mem n] at m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨y,n,by simp [d]⟩
        exact ⟨i,(mem_erase.mp m).2,by simp [d,(mem_erase.mp m).1]⟩
      rw [sig_of_notMem n] at m
      exact ⟨i,m,by simp [d,show i ≠ y from fun h => n (h ▸ m)]⟩
    obtain ⟨u,hu,v,hv,l⟩ := ok e he hd
    obtain ⟨a,ha,ia⟩ := back _ hu
    obtain ⟨b,hb,ib⟩ := back _ hv
    exact ⟨a,ha,b,hb,by rwa [ia,ib]⟩

theorem noncol : ¬ HCol J 5 := by
  rintro ⟨g,lt,ok⟩
  exact f.M.ncol (f.lift Subset.rfl lt fun _ he hd => ok _ (sig_mem_ident he hd))

theorem rx : Rem J 5 x := by
  obtain ⟨u,m,_⟩ := f.low
  apply (f.rem u m).mono
  intro e he
  obtain ⟨p,q⟩ := mem_del.mp he
  obtain ⟨a,b,_⟩ := mem_of_mem_ident p q
  exact mem_del.mpr ⟨a,fun h => disjoint_left.mp b h m⟩

theorem back (r : Rem J 5 w) (n : w ≠ x) : Rem E 5 w ∧ w ∉ T ∧ w ≠ y := by
  have l := le_hdeg_of_rem f.valid f.noncol r
  obtain ⟨e,m,u⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg J w by omega))
  obtain ⟨a,b⟩ := notMem_of_mem_ident f.nx f.ne m u
  refine ⟨?_,a,b⟩
  obtain ⟨g,lt,ok⟩ := r
  refine f.lift (filter_subset _ _) lt fun e he d => ?_
  obtain ⟨k,s⟩ := mem_del.mp he
  exact ok _ (mem_del.mpr ⟨sig_mem_ident k d,fun h => s ((mem_sig_of_ne n b).mp h)⟩)

theorem hi (r : High J w) : High E w := by
  by_cases n : w = x
  · subst w
    exact f.hx
  obtain ⟨p,_,q⟩ := f.back r.1 n
  have a := hdeg_ident_le (E := E) (L := T) n q
  have b := f.M.deg6 _ p
  have := r.2
  exact ⟨p,by omega⟩

theorem smaller : (verts J).card < (verts E).card := by
  obtain ⟨t,ht,_⟩ := f.low
  have e := (f.ex _ ht).2
  have tx : t ∈ verts E := mem_verts.mpr ⟨_,e,by simp⟩
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem tx)
  intro v hv
  obtain ⟨g,m,n⟩ := mem_verts.mp hv
  refine mem_erase.mpr ⟨fun eq => (notMem_of_mem_ident f.nx f.ne m n).1 (eq ▸ ht),?_⟩
  obtain ⟨u,k,_,rfl⟩ := mem_ident.mp m
  rcases mem_insert.mp (sig_subset n) with rfl|a
  · exact mem_verts.mpr ⟨_,e,by simp⟩
  exact mem_verts.mpr ⟨_,k,a⟩

def extAt (E : Finset (Finset V)) (T : Finset V) (x : V) :=
  E.filter fun e => x ∈ e ∧ Disjoint e T

theorem charge : hdeg J x + (extAt E T x ∩ extAt E T y).card ≤ 6 := by
  have p := card_avoid_add_le f.nx (fun _ l => (f.ex _ l).symm.2)
  have q := card_avoid_add_le f.ny (fun _ l => (f.ey _ l).symm.2)
  rw [f.sz,f.hx.2] at p
  rw [f.sz,f.hy.2] at q
  have s : ((J).filter fun e => x ∈ e) ⊆ (extAt E T x ∪ extAt E T y).image (sig x y) := by
    intro e he
    obtain ⟨m,n⟩ := mem_filter.mp he
    obtain ⟨a,b,d,rfl⟩ := mem_ident.mp m
    refine mem_image.mpr ⟨a,?_,rfl⟩
    rcases p_mem_sig.mp n with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨b,u,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,u,d⟩)
  have := (card_le_card s).trans card_image_le
  have := card_union_add_card_inter (extAt E T x) (extAt E T y)
  unfold extAt at *
  unfold hdeg
  omega

theorem bound : Bound J := by
  refine ⟨f.valid,f.noncol,⟨x,f.rx⟩,?_⟩
  intro w r
  by_cases n : w = x
  · subst w
    exact le_trans (Nat.le_add_right _ _) f.charge
  obtain ⟨m,_,p⟩ := f.back r n
  exact (hdeg_ident_le n p).trans (f.M.deg6 _ m)

end Fork
end BK9.Branch

/-! High neighbours of the identified vertex and the two ends that can supply them. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

omit f in
theorem old (na : a ≠ x) (nb : b ≠ x) (e : OAdj J a b) : OAdj E a b :=
  ⟨e.1,(mem_of_mem_ident e.2 (by simp [na.symm,nb.symm])).1⟩

def Side (E : Finset (Finset V)) (x y w : V) := OAdj E x w ∨ OAdj E y w

theorem origin (e : OAdj J x w) : Side E x y w ∨
    ∃ g ∈ extAt E T x ∩ extAt E T y, sig x y g = {x,w} := by
  obtain ⟨g,m,d,eq⟩ := mem_ident.mp e.2
  by_cases n : y ∈ g
  · by_cases l : x ∈ g
    · exact Or.inr ⟨g,mem_inter.mpr ⟨mem_filter.mpr ⟨m,l,d⟩,mem_filter.mpr ⟨m,n,d⟩⟩,eq⟩
    have t := eq_pair_of_sig n l e.1.symm eq
    rw [t] at m
    exact Or.inl (Or.inr ⟨ne_of_pair_mem f.M.wf m,m⟩)
  rw [sig_of_notMem n] at eq
  exact Or.inl (Or.inl ⟨e.1,eq ▸ m⟩)

theorem side (r : High J x) (e : OAdj J x w) : Side E x y w := by
  rcases f.origin e with t|⟨g,m,_⟩
  · exact t
  have := card_pos.mpr (show (extAt E T x ∩ extAt E T y).Nonempty from ⟨g,m⟩)
  have := f.charge
  have := r.2
  omega

theorem eitherSide (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    Side E x y a ∨ Side E x y b := by
  rcases f.origin p with t|⟨g,m,k⟩
  · exact Or.inl t
  rcases f.origin q with t|⟨e,s,l⟩
  · exact Or.inr t
  have d := f.charge
  have := le_hdeg_of_rem f.valid f.noncol f.rx
  have eq := card_le_one.mp (by omega : (extAt E T x ∩ extAt E T y).card ≤ 1) g m e s
  subst g
  exact False.elim (n (b2_pair_inj p.1.symm (k.symm.trans l)))

theorem unique (ra : High J a) (rb : High J b) (na : a ≠ x) (nb : b ≠ x) (n : a ≠ b) :
    (OAdj E x a → OAdj E x b → False) ∧ (OAdj E y a → OAdj E y b → False) := by
  obtain ⟨h,m,hh⟩ := f.high
  have ha : h ≠ a := fun e => (f.back ra.1 na).2.1 (e ▸ m)
  have hb : h ≠ b := fun e => (f.back rb.1 nb).2.1 (e ▸ m)
  exact ⟨fun p q => f.M.chain.two f.hx hh (f.hi ra) (f.hi rb) (f.ex _ m).symm p q ha hb n,
    fun p q => f.M.chain.two f.hy hh (f.hi ra) (f.hi rb) (f.ey _ m).symm p q ha hb n⟩

theorem split (r : High J x) (ra : High J a) (rb : High J b)
    (p : OAdj J x a) (q : OAdj J x b) (n : a ≠ b) :
    (OAdj E x a ∧ OAdj E y b) ∨ (OAdj E x b ∧ OAdj E y a) := by
  have l := f.unique ra rb p.1.symm q.1.symm n
  rcases f.side r p with i|i <;> rcases f.side r q with j|j
  · exact False.elim (l.1 i j)
  · exact Or.inl ⟨i,j⟩
  · exact Or.inr ⟨j,i⟩
  exact False.elim (l.2 i j)

theorem twoX (r : High J x) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J x a) (q : OAdj J x b) (s : OAdj J x c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  have u := f.unique ra rc p.1.symm s.1.symm ac
  have v := f.unique rb rc q.1.symm s.1.symm bc
  rcases f.split r ra rb p q ab with ⟨i,j⟩|⟨i,j⟩ <;> rcases f.side r s with k|k
  · exact u.1 i k
  · exact v.2 j k
  · exact v.1 i k
  exact u.2 j k

theorem noThird (ra : High J a) (rb : High J b) (rc : High J c)
    (na : a ≠ x) (nb : b ≠ x) (nc : c ≠ x) (p : OAdj J a b) (q : OAdj J a c)
    (bc : b ≠ c) (s : Side E x y a) : False := by
  have i := old na nb p
  have j := old na nc q
  rcases s with l|l
  · exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hx i j l.symm bc nb nc
  exact f.M.chain.two (f.hi ra) (f.hi rb) (f.hi rc) f.hy i j l.symm bc
    (f.back rb.1 nb).2.2 (f.back rc.1 nc).2.2

theorem two (rw : High J w) (ra : High J a) (rb : High J b) (rc : High J c)
    (p : OAdj J w a) (q : OAdj J w b) (s : OAdj J w c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : False := by
  by_cases n : w = x
  · subst w
    exact f.twoX rw ra rb rc p q s ab ac bc
  by_cases u : a = x
  · subst a
    exact f.noThird rw rb rc n ab.symm ac.symm q s bc (f.side ra p.symm)
  by_cases v : b = x
  · subst b
    exact f.noThird rw ra rc n ab bc.symm p s ac (f.side rb q.symm)
  by_cases t : c = x
  · subst c
    exact f.noThird rw ra rb n ac bc p q ab (f.side rc s.symm)
  exact f.M.chain.two (f.hi rw) (f.hi ra) (f.hi rb) (f.hi rc)
    (old n u p) (old n v q) (old n t s) ab ac bc

end Fork
end BK9.Branch

/-! A minimum-degree-two set through a specified high vertex must contain its triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem Chain.force (k : Chain E) (u : High E h) (v : High E x) (w : High E y)
    (p : OAdj E h x) (q : OAdj E h y) (ne : x ≠ y)
    (S : Finset V) (m : h ∈ S) (hi : ∀ a ∈ S, High E a) (d : ∀ a ∈ S, Two E S a) :
    OAdj E x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := k.cycles S ⟨h,m⟩ hi d
    have hit (i j : V) (ri : High E i) (rj : High E j) (l : OAdj E h i)
        (r : OAdj E h j) (t : OAdj E i j) : OAdj E x y := by
      have ends (z) (rz : High E z) (e : OAdj E h z) : z = i ∨ z = j := by
        by_contra! no
        exact k.two u rz ri rj e l r no.1 no.2 t.1
      rcases ends _ v p with rfl|rfl <;> rcases ends _ w q with eq|eq
      · exact False.elim (ne eq.symm)
      · rwa [eq]
      · rw [eq]
        exact t.symm
      · exact False.elim (ne eq.symm)
    by_cases na : h = a
    · subst a
      exact hit _ _ (hi _ mb) (hi _ mc) ab ac bc
    by_cases nb : h = b
    · subst b
      exact hit _ _ (hi _ ma) (hi _ mc) ab.symm bc ac
    by_cases nc : h = c
    · subst c
      exact hit _ _ (hi _ ma) (hi _ mb) ac.symm bc.symm ab
    let R := S \ {a,b,c}
    have sub : R ⊆ S := sdiff_subset
    refine ih R ⟨sub,fun l => (mem_sdiff.mp (l ma)).2 (by simp)⟩
      (mem_sdiff.mpr ⟨m,by simp [na,nb,nc]⟩) (fun i mi => hi _ (sub mi)) ?_
    intro i mi
    have l := (mem_sdiff.mp mi).2
    simp only [mem_insert,mem_singleton,not_or] at l
    have keep (j) (mj : j ∈ S) (e : OAdj E i j) : j ∈ R := by
      refine mem_sdiff.mpr ⟨mj,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact k.two (hi _ ma) (hi _ (sub mi)) (hi _ mb) (hi _ mc) e.symm ab ac l.2.1 l.2.2 bc.1
      · exact k.two (hi _ mb) (hi _ (sub mi)) (hi _ ma) (hi _ mc) e.symm ab.symm bc l.1 l.2.2 ac.1
      exact k.two (hi _ mc) (hi _ (sub mi)) (hi _ ma) (hi _ mb) e.symm ac.symm bc.symm l.1 l.2.1 ab.1
    obtain ⟨j,mj,z,mz,n,s,t⟩ := d _ (sub mi)
    exact ⟨j,keep _ mj s,z,keep _ mz t,n,s,t⟩

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem outside (S : Finset V) (hi : ∀ a ∈ S, High J a)
    (d : ∀ a ∈ S, Two J S a) : x ∉ S := by
  intro m
  obtain ⟨h,mh,hh⟩ := f.high
  obtain ⟨a,ma,b,mb,ne,p,q⟩ := d x m
  let R := insert h (insert y S)
  have sub : S ⊆ R := fun _ l => mem_insert_of_mem (mem_insert_of_mem l)
  have ri (i) (mi : i ∈ R) : High E i := by
    simp only [R,mem_insert] at mi
    rcases mi with rfl|rfl|mi
    · exact hh
    · exact f.hy
    exact f.hi (hi _ mi)
  have split := f.split (hi _ m) (hi _ ma) (hi _ mb) p q ne
  have ox : ∃ t ∈ S, t ≠ x ∧ OAdj E x t := by
    rcases split with s|s
    · exact ⟨a,ma,p.1.symm,s.1⟩
    exact ⟨b,mb,q.1.symm,s.1⟩
  have oy : ∃ t ∈ S, t ≠ x ∧ OAdj E y t := by
    rcases split with s|s
    · exact ⟨b,mb,q.1.symm,s.2⟩
    exact ⟨a,ma,p.1.symm,s.2⟩
  have rm : h ∈ R := mem_insert_self ..
  have ry : y ∈ R := mem_insert_of_mem (mem_insert_self ..)
  apply f.miss
  refine (f.M.chain.force hh f.hx f.hy (f.ex _ mh) (f.ey _ mh) f.ne R rm ri ?_).2
  intro i mi
  simp only [R,mem_insert] at mi
  rcases mi with rfl|rfl|mi
  · exact ⟨x,sub m,y,ry,f.ne,f.ex _ mh,f.ey _ mh⟩
  · obtain ⟨t,l,n,e⟩ := oy
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ey _ mh).symm⟩
  by_cases n : i = x
  · subst i
    obtain ⟨t,l,n,e⟩ := ox
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ex _ mh).symm⟩
  obtain ⟨j,mj,z,mz,jz,ij,iz⟩ := d _ mi
  have swap (t) (mt : t ∈ S) (nt : t ≠ x) (it : OAdj J i t) (ix : OAdj J i x) :
      Two E R i := by
    rcases f.side (hi _ m) ix.symm with e|e
    · exact ⟨t,sub mt,x,sub m,nt,old n nt it,e.symm⟩
    exact ⟨t,sub mt,y,ry,(f.back (hi _ mt).1 nt).2.2,old n nt it,e.symm⟩
  by_cases l : j = x
  · subst j
    exact swap _ mz jz.symm iz ij
  by_cases r : z = x
  · subst z
    exact swap _ mj jz ij iz
  exact ⟨j,sub mj,z,sub mz,jz,old n l ij,old n r iz⟩

end Fork
end BK9.Branch

/-! Preservation of the path and triangle conditions, followed by the induction step. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem chain : Chain J := by
  refine ⟨fun i j k l => f.two i j k l,?_,?_⟩
  · intro a b c w ra rb rc ab ac bc wa wb wc
    have n : x ∉ ({a,b,c} : Finset V) := by
      apply f.outside
      · intro v m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
      intro v m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨b,by simp,c,by simp,bc.1,ab,ac⟩
      · exact ⟨a,by simp,c,by simp,ac.1,ab.symm,bc⟩
      exact ⟨a,by simp,b,by simp,ab.1,ac.symm,bc.symm⟩
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at n
    obtain ⟨na,nb,nc⟩ := n
    by_cases nw : w = x
    · subst w
      rcases f.eitherSide wa wb ab.1 with h|h
      · exact f.noThird ra rb rc na.symm nb.symm nc.symm ab ac bc.1 h
      exact f.noThird rb ra rc nb.symm na.symm nc.symm ab.symm bc ac.1 h
    exact f.M.chain.fan (f.hi ra) (f.hi rb) (f.hi rc)
      (old na.symm nb.symm ab) (old na.symm nc.symm ac) (old nb.symm nc.symm bc)
      (old nw na.symm wa) (old nw nb.symm wb) (old nw nc.symm wc)
  intro S nonempty hi d
  have n := f.outside S hi d
  have out (i) (mi : i ∈ S) : i ≠ x := fun h => n (h ▸ mi)
  have up (i) (mi : i ∈ S) (j) (mj : j ∈ S) (e : OAdj J i j) := old (out _ mi) (out _ mj) e
  have hi' (i) (m : i ∈ S) := f.hi (hi i m)
  have d' (i) (m : i ∈ S) : Two E S i := by
    obtain ⟨b,mb,c,mc,bc,ib,ic⟩ := d i m
    exact ⟨b,mb,c,mc,bc,up _ m _ mb ib,up _ m _ mc ic⟩
  obtain ⟨a,ma⟩ := nonempty
  obtain ⟨b,mb,c,mc,bc,ab,ac⟩ := d _ ma
  have e := f.M.chain.force (hi' _ ma) (hi' _ mb) (hi' _ mc)
    (up _ ma _ mb ab) (up _ ma _ mc ac) bc S ma hi' d'
  refine ⟨a,ma,b,mb,c,mc,ab,ac,?_⟩
  obtain ⟨i,mi,j,mj,ij,bi,bj⟩ := d _ mb
  by_cases l : c = i
  · rwa [l]
  by_cases r : c = j
  · rwa [r]
  exact False.elim (f.M.chain.two (hi' _ mb) (hi' _ mc) (hi' _ mi) (hi' _ mj)
    e (up _ mb _ mi bi) (up _ mb _ mj bj) l r ij)

theorem impossible : False := by
  have m : Hyp J := ⟨f.bound,f.chain⟩
  obtain ⟨K,sz,cl⟩ := f.ih J f.smaller m
  have hx : x ∈ K := by
    by_contra n
    exact f.nk ⟨K,sz,oclique_of_ident cl n⟩
  have r := b1_all_rem m sz cl hx f.rx
  have cl' : OClique J (K.erase x) :=
    fun i mi j mj => cl _ (mem_erase.mp mi).2 _ (mem_erase.mp mj).2
  apply no_five f.M f.nk f.ih (Q := K.erase x) (by rw [card_erase_of_mem hx,sz])
    (oclique_of_ident cl' (notMem_erase x K))
  intro i mi
  obtain ⟨n,l⟩ := mem_erase.mp mi
  exact (f.back (r _ l) n).1

end Fork
end BK9.Branch
