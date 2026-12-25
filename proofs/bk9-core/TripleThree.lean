import TripleGrowth

/-! Three-demand growth after unrooting a split guard and its support.
The five-incidence step is broken out to make the local hypothesis explicit. -/

namespace TripleThree
open Finset TripleGrowth
open scoped Classical
variable {V L : Type} [Fintype L]

/-- A port at the demand and a port at the support consist of two edges
each. After solving the second edges, place w first, then the demand.
No other edge under consideration touches the two removed vertices. -/
theorem lift {d w : V} (dw : d ≠ w) (old : V → Bool)
    (a b u v x y : V)
    (away : ∀ t ∈ [b,u,v,x,y], t ≠ d ∧ t ≠ w)
    (left : old u = old v) (right : old x = old y) :
    ∃ c : V → Bool, (∀ z, z ≠ d → z ≠ w → c z = old z) ∧
      c d = c a ∧ c u = c v ∧ c w = c b ∧ c x = c y := by
  let f := fun z => if z = w then old b else old z
  let c := fun z => if z = d then f a else f z
  have e (z) (hd : z ≠ d) (hw : z ≠ w) : c z = old z := by simp [c, f, hd, hw]
  have r (z) (hz : z ∈ [b,u,v,x,y]) : c z = old z := e _ (away z hz).1 (away z hz).2
  refine ⟨c,e,by simp [c],?_,?_,?_⟩
  · rwa [r u (by simp), r v (by simp)]
  · rw [r b (by simp)]; simp [c,f,dw.symm]
  · rwa [r x (by simp), r y (by simp)]

namespace BoardProof
variable (B : Board V L) {K J : Finset L} {S : Finset V} {l : L}

noncomputable def atV (J : Finset L) (v : V) := ∑ l ∈ J, B.useAt l v
noncomputable def mass (l : L) (S : Finset V) (p : C) := ∑ v ∈ S, B.wt l p v

/-- Consequences of a port being empty, an edge or a path.
In the demand representation a port has only two marked vertices,
of weights two and one, so both implications are vacuous. -/
structure Linked : Prop where
  span : ∀ l p (T : Finset V), T.card = 3 → (∀ q ∈ T, 0 < B.wt l p q) →
    l ∉ B.demands ∧ B.Inside l T ∧ 4 ≤ mass B l T p
  ends : ∀ l p x y, x ≠ y → B.wt l p x = 1 → B.wt l p y = 1 →
    l ∉ B.demands ∧ (∀ S : Finset V, mass B l S p = 0 →
      B.Inside l {x,y} ∨ ∃ u ∉ insert x (insert y S), 2 ≤ B.wt l p u ∧ B.Inside l {x,y,u})

theorem monoInside {T : Finset V} (h : B.Inside l S) (sub : S ⊆ T) : B.Inside l T := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun v hv => sub (hp v hv)⟩

theorem monoFixed {T : Finset V} (h : B.Fixed J S) (sub : S ⊆ T) : B.Fixed J T :=
  fun r hr => monoInside B (h r hr) sub

theorem split_room (J : Finset L) (S T : Finset V) (h : Disjoint T S) :
    B.room J (T ∪ S) = B.room J T + B.room J S := by
  simp only [Board.room, Board.used, sum_union h, sum_add_distrib]

theorem unit (l : L) (S : Finset V) : ∑ p, mass B l S p = B.used l S := by
  unfold mass Board.used Board.useAt
  rw [sum_comm]

theorem touch (h : ¬ B.Clear l S) (p : C) : 1 ≤ mass B l S p := by
  obtain ⟨v,hv,h⟩ := B.touch h p
  exact Nat.le_trans h (single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) hv)

theorem need (trap : B.Trapped) (fix : B.Fixed J S)
    (near : ∃ d ∈ B.demands, d ∉ J) (far : (J ∩ B.demands).Nonempty) :
    3 ≤ B.room J S := by
  obtain ⟨k,hk,b⟩ := B.block trap fix near far
  have := B.three b
  have := B.erase_room hk S
  omega


theorem sums (f : C → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset C) = {0,1,2} by decide]
  simp [Nat.add_assoc]

theorem missing (h : B.used l S ≤ 1) :
    ∃ p r, p ≠ r ∧ mass B l S p = 0 ∧ mass B l S r = 0 := by
  rw [← unit, sums] at h
  by_cases a : mass B l S 0 = 0
  · by_cases b : mass B l S 1 = 0
    · exact ⟨0,1,by decide,a,b⟩
    exact ⟨0,2,by decide,a,by omega⟩
  exact ⟨1,2,by decide,by omega,by omega⟩

theorem two_le (f : C → ℕ) {p r : C} (ne : p ≠ r) :
    f p + f r ≤ ∑ i, f i := by
  have := add_sum_erase univ f (mem_univ r)
  have := single_le_sum (s := univ.erase r) (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ p⟩)
  omega

theorem hits {x : V} {p : C} (b : ¬ B.Clear l (insert x S))
    (miss : mass B l S p = 0) : 0 < B.wt l p x := by
  obtain ⟨v,hv,hv'⟩ := B.touch b p
  rcases mem_insert.mp hv with rfl|hv
  · exact hv'
  have t := single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) hv
  unfold mass at miss
  omega

theorem erase_at (h : l ∈ J) (x : V) :
    B.useAt l x + atV B (J.erase l) x = atV B J x := B.erase_at h x

theorem few (h : l ∈ J) {x : V} (small : atV B J x ≤ 2)
    (b : ¬ B.Clear l (insert x S)) : 1 ≤ B.used l S := by
  have := B.three b
  have := erase_at B h x
  by_cases e : x ∈ S
  · rw [insert_eq_of_mem e] at *; omega
  rw [show B.used l (insert x S) = B.useAt l x + B.used l S from sum_insert e] at *
  omega

theorem at_two {x : V} (h : l ∈ J) (small : atV B J x ≤ 2)
    (b : ¬ B.Clear l (insert x S)) (low : B.used l S ≤ 1) {p : C}
    (miss : mass B l S p = 0) :
    B.wt l p x = 1 ∧ atV B (J.erase l) x = 0 := by
  obtain ⟨i,j,ne,a,c⟩ := missing B low
  obtain ⟨r,pr,hr⟩ : ∃ r, p ≠ r ∧ mass B l S r = 0 := by
    by_cases e : p = i
    · exact ⟨j,e ▸ ne,c⟩
    exact ⟨i,e,a⟩
  have := hits B b miss
  have := hits B b hr
  have t : B.wt l p x + B.wt l r x ≤ B.useAt l x :=
    two_le (fun i => B.wt l i x) pr
  have := erase_at B h x
  omega

theorem cost {T : Finset V} (small : ∀ x ∈ T, atV B J x ≤ 2) :
    B.room J T ≤ T.card * 2 := by
  unfold Board.room Board.used
  rw [sum_comm]
  have t := sum_le_sum (s := T) small
  simpa [atV] using t

theorem no_three (link : Linked B) {T : Finset V} (ht : T.card = 3)
    (small : ∀ x ∈ T, B.useAt l x ≤ 2)
    (low : B.used l S ≤ 1) (b : ∀ x ∈ T, ¬ B.Clear l (insert x S)) : False := by
  obtain ⟨p,r,ne,a,c⟩ := missing B low
  have := (link.span l p T ht (fun x hx => hits B (b x hx) a)).2.2
  have := (link.span l r T ht (fun x hx => hits B (b x hx) c)).2.2
  have e := two_le (mass B l T) ne
  rw [unit] at e
  have t := sum_le_sum (s := T) small
  rw [sum_const,ht,show 3 • (2 : ℕ) = 6 by decide] at t
  unfold Board.used at *
  omega


theorem after {x : V} (trap : B.Trapped)
    (near : ∃ d ∈ B.demands, d ∉ J) (far : (J ∩ B.demands).Nonempty)
    (fix : B.Fixed J (insert x S)) (small : atV B J x ≤ 2)
    (low : B.room J S ≤ 1) :
    ∃ k ∈ J, ¬ B.Clear k (insert x S) ∧ B.used k S = 1 ∧
      B.room J S = 1 ∧ atV B J x = 2 ∧ B.useAt k x = 2 := by
  obtain ⟨k,hk,b⟩ := B.block trap fix near far
  have := B.three b
  have := erase_at B hk x
  have := B.erase_room hk S
  have t : B.used k (insert x S) ≤ B.useAt k x + B.used k S := by
    by_cases e : x ∈ S
    · rw [insert_eq_of_mem e]; omega
    exact le_of_eq (sum_insert e)
  exact ⟨k,hk,b,by omega,by omega,by omega,by omega⟩

theorem far_erase (far : (J ∩ B.demands).Nonempty) (out : l ∉ B.demands) :
    (J.erase l ∩ B.demands).Nonempty := by
  obtain ⟨v,hv⟩ := far
  exact ⟨v,by simp at hv; simp [hv,show v ≠ l by rintro rfl; exact out hv.2]⟩

theorem near_erase (near : ∃ d ∈ B.demands, d ∉ J) (l : L) :
    ∃ d ∈ B.demands, d ∉ J.erase l := by
  obtain ⟨d,hd,h⟩ := near
  exact ⟨d,hd,fun t => h (mem_of_mem_erase t)⟩

theorem distinct (trap : B.Trapped) (link : Linked B)
    (near : ∃ d ∈ B.demands, d ∉ J) (far : (J ∩ B.demands).Nonempty)
    {x y : V} (xy : x ≠ y) (xo : x ∉ S) (yo : y ∉ S)
    (fix : B.Fixed J (insert x S))
    (sx : atV B J x ≤ 2) (sy : atV B J y ≤ 2)
    (hl : l ∈ J) (one : B.used l S = 1) (cap : B.room J S ≤ 2)
    (bx : ¬ B.Clear l (insert x S)) (by' : ¬ B.Clear l (insert y S)) :
    B.room J S = 2 ∧
      ∃ u v k, u ≠ v ∧ k ∈ J.erase l ∧ B.used k S = 1 ∧
        2 ≤ B.useAt l u ∧ 2 ≤ B.useAt l v ∧
        B.useAt k u = 2 ∧ B.useAt k v = 2 ∧
        ∀ p, mass B k S p = 0 → 0 < B.wt k p u ∧ 0 < B.wt k p v := by
  let Q := insert x (insert y S)
  obtain ⟨p,r,ne,a,c⟩ := missing B one.le
  have X := at_two B hl sx bx one.le a
  have Y := at_two B hl sy by' one.le a
  have old := B.erase_room hl S
  have eq : B.room (J.erase l) Q = B.room (J.erase l) S := by
    unfold Q
    rw [B.insert_room _ (by simp [xy,xo]), B.insert_room _ yo]
    change atV B _ x + (atV B _ y + _) = _
    rw [X.2,Y.2]; omega
  have low : B.room (J.erase l) Q ≤ 1 := by omega
  have fixed : B.Fixed J Q := monoFixed B fix (by unfold Q; intro z; simp; tauto)
  have nr := near_erase B near l
  have arm (i : C) (m : mass B l S i = 0) :
      ∃ u k, k ∈ J.erase l ∧ B.used k S = 1 ∧ B.room J S = 2 ∧
        2 ≤ B.wt l i u ∧ B.useAt k u = 2 ∧
        ∀ j, mass B k S j = 0 → 0 < B.wt k j u := by
    obtain ⟨out,h⟩ := link.ends l i x y xy (at_two B hl sx bx one.le m).1
      (at_two B hl sy by' one.le m).1
    have fr := far_erase B far out
    rcases h S m with z|⟨u,_,w,z⟩
    · have inc := monoInside B z (show ({x,y} : Finset V) ⊆ Q by simp [Q])
      have := need B trap (B.retire fixed (Subset.refl Q) inc) nr fr
      omega
    have inc := monoInside B z (show ({x,y,u} : Finset V) ⊆ insert u Q by intro w; simp [Q]; tauto)
    have su : atV B (J.erase l) u ≤ 2 := by
      have := erase_at B hl u
      have : atV B J u ≤ 4 := B.degree_le J u
      have := B.port_le l i u
      omega
    obtain ⟨k,hk,b,uk,room,_,ku⟩ := after B trap nr fr
      (B.retire fixed (subset_insert _ _) inc) su low
    have oldK : B.used k Q = B.used k S := by
      have := erase_at B hk x
      have := erase_at B hk y
      unfold Q Board.used
      rw [sum_insert (by simp [xy,xo]),sum_insert yo]
      omega
    refine ⟨u,k,hk,by omega,by omega,w,ku,fun j hj => hits B b ?_⟩
    have := erase_at B hk x
    have := erase_at B hk y
    have := B.port_le k j x
    have := B.port_le k j y
    unfold Q mass
    unfold mass at hj
    rw [sum_insert (by simp [xy,xo]),sum_insert yo]
    omega
  obtain ⟨u,k,hk,ku,h2,wu,uu,pu⟩ := arm p a
  obtain ⟨v,t,ht,kv,_,wv,vv,pv⟩ := arm r c
  have same : k = t := by
    by_contra h
    have := B.erase_room ht S
    have := B.erase_room (mem_erase.mpr ⟨h,hk⟩) S
    omega
  subst t
  have uv : u ≠ v := by
    rintro rfl
    have h : B.wt l p u + B.wt l r u ≤ B.useAt l u := two_le (fun i => B.wt l i u) ne
    have := erase_at B hl u
    have := erase_at B hk u
    have : atV B J u ≤ 4 := B.degree_le J u
    omega
  exact ⟨h2,u,v,k,uv,hk,ku,wu.trans (B.port_le _ _ _),wv.trans (B.port_le _ _ _),
    uu,vv,fun i hi => ⟨pu i hi,pv i hi⟩⟩


theorem triple (trap : B.Trapped) (link : Linked B)
    (near : ∃ d ∈ B.demands, d ∉ J) (far : (J ∩ B.demands).Nonempty)
    {T : Finset V} (ht : T.card = 3) (dis : Disjoint T S)
    (fix : B.Fixed J (T ∪ S)) (small : ∀ x ∈ T, atV B J x ≤ 2)
    (cap : B.room J S ≤ 2) (hl : l ∈ J)
    (b : ∀ x ∈ T, ¬ B.Clear l (insert x S)) : False := by
  have sl (x) (hx : x ∈ T) : B.useAt l x ≤ 2 := by
    have := erase_at B hl x
    have := small x hx
    omega
  have old := B.erase_room hl S
  by_cases low : B.used l S ≤ 1
  · exact no_three B link ht sl low b
  obtain ⟨p,hp⟩ := B.low_port (l := l) (S := S) (n := 1) (by omega)
  have m : mass B l S p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hp)
  obtain ⟨out,inside,weight⟩ := link.span l p T ht (fun x hx => hits B (b x hx) m)
  have a := need B trap (B.retire fix (Subset.refl _) (monoInside B inside subset_union_left))
    (near_erase B near l) (far_erase B far out)
  have c := cost B small
  have e := B.erase_room hl T
  have t := split_room B (J.erase l) S T dis
  have u := single_le_sum (f := mass B l T) (fun _ _ => Nat.zero_le _) (mem_univ p)
  rw [unit] at u
  omega

theorem fork (trap : B.Trapped) (link : Linked B)
    (near : ∃ d ∈ B.demands, d ∉ J) (far : (J ∩ B.demands).Nonempty)
    {T : Finset V} (ht : T.card ≤ 3) (dis : Disjoint T S)
    (fix : ∀ x ∈ T, B.Fixed J (insert x S))
    (small : ∀ x ∈ T, atV B J x ≤ 2)
    (less : B.room J S < T.card) : False := by
  have h (x) (hx : x ∈ T) := B.block trap (fix x hx) near far
  have : Nonempty L := ⟨near.choose⟩
  choose! k live blocks using h
  let counts := fun i => (T.filter fun x => k x = i).card
  have sum : ∑ i ∈ J, counts i = T.card := by
    have f (i : L) : counts i = ∑ x ∈ T, if k x = i then 1 else 0 := by
      rw [← sum_filter]; simp [counts]
    simp only [f]
    rw [sum_comm]
    apply Eq.trans _ (show ∑ _ ∈ T, (1:ℕ) = T.card by simp)
    exact sum_congr rfl (fun x hx => by rw [sum_eq_single_of_mem (k x) (live x hx)]; simp; intro j _ ne; simp [Ne.symm ne])
  obtain ⟨l,hl,big⟩ : ∃ l ∈ J, B.used l S < counts l := by
    by_contra! le
    have t := sum_le_sum (s := J) le
    unfold Board.room at less
    omega
  let A := T.filter fun x => k x = l
  change B.used l S < A.card at big
  have sub : A ⊆ T := filter_subset _ _
  have ca := card_le_card sub
  have b (x) (hx : x ∈ A) : ¬ B.Clear l (insert x S) := by
    rw [← (mem_filter.mp hx).2]; exact blocks x (sub hx)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have pos := few B hl (small _ (sub hx)) (b x hx)
  by_cases all : A.card = 3
  · have eq := eq_of_subset_of_card_le sub (by omega)
    rw [eq] at b
    have tx := sub hx
    exact triple B trap link near far (by omega : T.card = 3) dis
      (monoFixed B (fix x tx) (by intro i hi; rcases mem_insert.mp hi with rfl|hin; exact mem_union_left _ tx; exact mem_union_right _ hin))
      small (by omega) hl b
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ A, x ≠ y := by
    by_contra! he
    have := card_le_card (show A ⊆ {x} by intro i hi; simp [he i hi])
    simp at this
    omega
  have tx := sub hx
  have ty := sub hy
  obtain ⟨two,u,v,r,uv,hr,ur,wu,wv,ru,rv,m⟩ := distinct B trap link near far hne
    (disjoint_left.mp dis tx) (disjoint_left.mp dis ty) (fix x tx)
    (small _ tx) (small _ ty) hl (by omega) (by omega) (b x hx) (b y hy)
  obtain ⟨z,hz,za⟩ : ∃ z ∈ T, z ∉ A := by
    by_contra! le
    have := card_le_card (show T ⊆ A from fun i hi => le i hi)
    omega
  have kl : k z ≠ l := fun e => za (mem_filter.mpr ⟨hz,e⟩)
  have kr : k z = r := by
    by_contra ne
    have := few B (live z hz) (small z hz) (blocks z hz)
    have := B.erase_room hl S
    have := B.erase_room hr S
    have := B.erase_room (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨kl,live z hz⟩⟩) S
    omega
  have bz := blocks z hz
  rw [kr] at bz
  have sz := small z hz
  have := erase_at B hl z
  have := erase_at B hr z
  have rz : B.useAt r z = 2 := by
    have := B.three bz
    rw [show B.used r (insert z S) = B.useAt r z + B.used r S from
      sum_insert (disjoint_left.mp dis hz)] at this
    omega
  have uz : u ≠ z := by rintro rfl; omega
  have vz : v ≠ z := by rintro rfl; omega
  let W : Finset V := {u,v,z}
  have cw : W.card = 3 := by simp [W,uv,uz,vz]
  have wr : B.used r W ≤ 6 := by simp [W, Board.used, uv,uz,vz,ru,rv,rz]
  obtain ⟨i,j,ij,ai,aj⟩ := missing B ur.le
  have high (p) (a : mass B r S p = 0) : 4 ≤ mass B r W p := by
    apply (link.span r p W cw ?_).2.2
    intro q hq
    simp [W] at hq
    rcases hq with rfl|rfl|rfl
    · exact (m p a).1
    · exact (m p a).2
    · exact hits B bz a
  have := high i ai
  have := high j aj
  have t := two_le (mass B r W) ij
  rw [unit] at t
  omega


theorem five (trap : B.Trapped) (link : Linked B) (hl : l ∈ K) (hd : l ∈ B.demands)
    (far : (K.erase l ∩ B.demands).Nonempty) (fix : B.Fixed K S)
    (cap : B.room K S ≤ 5) (b : ¬ B.Clear l S) : False := by
  let P := univ.filter (fun p => mass B l S p < 2)
  have lo (i) (hi : i ∈ P) := B.path_move hd b i (mem_filter.mp hi).2
  have : Nonempty V := ⟨(B.path l hd 0).choose⟩
  choose! m out hit inside using lo
  have nr : ∃ d ∈ B.demands, d ∉ K.erase l := ⟨l,hd,notMem_erase _ _⟩
  have costP : 6 ≤ B.used l S + P.card := by
    have e : P.card = ∑ i : C, if mass B l S i < 2 then 1 else 0 := by
      rw [← sum_filter]; simp [P]
    rw [e, ← unit, sums, sums]
    have := touch B b 0
    have := touch B b 1
    have := touch B b 2
    split_ifs <;> omega
  have old := B.erase_room hl S
  have deg (i) (hi : i ∈ P) : B.useAt l (m i) ≤ 3 ∧ atV B (K.erase l) (m i) ≤ 2 := by
    have := need B trap (B.retire fix (subset_insert _ _) (inside i hi)) nr far
    rw [B.insert_room _ (out i hi)] at this
    change 3 ≤ atV B _ _ + _ at this
    have := erase_at B hl (m i)
    have : atV B K (m i) ≤ 4 := B.degree_le _ _
    have := (hit i hi).trans (B.port_le l i (m i))
    have := B.three b
    omega
  have inj : Set.InjOn m (↑P) := by
    intro i hi j hj eq
    by_contra ne
    have h := hit j hj
    rw [← eq] at h
    have e := hit i hi
    have u : B.wt l i (m i) + B.wt l j (m i) ≤ B.useAt l (m i) :=
      two_le (fun r => B.wt l r (m i)) ne
    have := (deg i hi).1
    omega
  have eq := card_image_of_injOn inj
  apply fork B trap link nr far (T := P.image m) (S := S)
  · rw [eq]; exact card_le_univ P
  · refine disjoint_left.mpr ?_
    intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact out i hi
  · intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact B.retire fix (subset_insert _ _) (inside i hi)
  · intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (deg i hi).2
  · omega

theorem grow (light : B.LightBackground) (link : Linked B)
    (trap : B.Trapped) (K : Finset L) (S : Finset V)
    (near : ∃ d ∈ B.demands, d ∉ K) (fix : B.Fixed K S)
    (far : 2 ≤ (K ∩ B.demands).card) (cap : B.room K S ≤ 5) : False := by
  obtain ⟨l,hl,b⟩ := B.block trap fix near (card_pos.mp (by omega))
  have eq : K.erase l ∩ B.demands = (K ∩ B.demands).erase l := by
    ext; simp
  by_cases hd : l ∈ B.demands
  · have count := card_erase_add_one (mem_inter.mpr ⟨hl,hd⟩)
    rw [← eq] at count
    exact five B trap link hl hd (card_pos.mp (by omega)) fix cap b
  obtain ⟨T,fix',le⟩ := B.background light hl hd fix b
  have outside : l ∉ K ∩ B.demands := by simp [hd]
  rw [erase_eq_of_notMem outside] at eq
  exact grow light link trap (K.erase l) T (near_erase B near _) fix'
    (by rw [eq]; exact far) (le.trans cap)
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl


/-- Three demands suffice when the ports are connected. -/
theorem separate (light : B.LightBackground) (link : Linked B)
    (h : 3 ≤ B.demands.card) : ∃ K S, B.Separates K S := by
  by_contra! trap
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < B.demands.card by omega)
  obtain ⟨x,y,ne,hx,hy⟩ := B.path d hd 0
  let S : Finset V := {x,y}
  have inside : B.Inside d S := by
    refine ⟨0,fun v w => ?_⟩
    by_contra out
    simp [S] at out
    simp [Board.wt,hx,hy,out] at w
  have fix : B.Fixed (univ.erase d) S := by
    intro l hl
    simp at hl
    exact hl.symm ▸ inside
  have count : 2 ≤ (univ.erase d ∩ B.demands).card := by
    have e : univ.erase d ∩ B.demands = B.demands.erase d := by ext; simp
    rw [e]
    have := card_erase_add_one hd
    omega
  have cap : B.room (univ.erase d) S ≤ 5 := by
    have a := B.erase_room (mem_univ d) S
    have c : B.room univ S ≤ 8 := by
      unfold Board.room Board.used
      rw [sum_comm]
      simp only [S,sum_pair ne]
      exact Nat.add_le_add (B.degree_le _ x) (B.degree_le _ y)
    have b : 3 ≤ B.used d S := by
      have u := B.port_le d 0 x
      have v := B.port_le d 0 y
      simp [Board.wt,hx,hy,ne,ne.symm] at u v
      simp only [Board.used,S,sum_pair ne]
      omega
    omega
  exact grow B light link trap _ S ⟨d,hd,notMem_erase _ _⟩ fix count cap

#print axioms lift
#print axioms five
#print axioms separate
end BoardProof
end TripleThree
