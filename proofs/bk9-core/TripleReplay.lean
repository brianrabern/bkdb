import TripleGrowth

/-! Replay of a path inside a larger cut. See TRIANGLE_REPLAY.md.
See also TRIANGLE_STARS.md. Only short backgrounds must miss a port
at every vertex. The five-incidence input is staged by exactness. -/
namespace TripleReplay
open TripleGrowth Finset
open scoped Classical
variable {V L : Type} [Fintype L] {B : Board V L} {X : L}

def Ready (B : Board V L) (K : Finset L) (S : Finset V) : Prop :=
  B.Fixed K S ∧ (∃ d ∈ B.demands, d ∉ K) ∧ 2 ≤ (K ∩ B.demands).card

/-- The local input of TRIANGLE_MONO §2, conditional on a trap. -/
def Five (B : Board V L) : Prop :=
  ∀ K S, Ready B K S → B.room K S ≤ 5 →
    ∀ d ∈ K, d ∈ B.demands → B.Clear d S

structure Path (B : Board V L) (d : L) (p : C) (m t : V) : Prop where
  ne : m ≠ t
  wt : ∀ v, B.wt d p v = (if v = m then 2 else 0) + (if v = t then 1 else 0)

/-- Every starting path leaves exactly five incidences of other labels. -/
def Exact (B : Board V L) : Prop := ∀ d ∈ B.demands, ∀ p m t,
  Path B d p m t → B.room (univ.erase d) {m,t} = 5

/-- Before proving exactness only the case with X retired is needed. -/
def Staged (B : Board V L) (X : L) : Prop :=
  ∀ K S, Ready B K S → B.room K S ≤ 5 → X ∉ K ∨ Exact B →
    ∀ d ∈ K, d ∈ B.demands → B.Clear d S

/-- The short port is either empty or a single edge. -/
structure Rules (B : Board V L) (X : L) : Prop where
  trap : B.Trapped
  five : Staged B X
  bg : X ∉ B.demands
  short : ∀ l, l ∉ B.demands → l ≠ X → ∀ S, ¬ B.Clear l S →
    ∃ w ∉ S, 1 ≤ B.useAt l w ∧ B.Inside l (insert w S)

variable {K J : Finset L} {S T : Finset V} {l d : L} {v : V}

theorem mono_used (st : S ⊆ T) (l : L) : B.used l S ≤ B.used l T :=
  sum_le_sum_of_subset st

theorem nextReady (h : Ready B K S) (st : S ⊆ T) (i : B.Inside l T)
    (n : l ∉ B.demands ∨ 3 ≤ (K ∩ B.demands).card) :
    Ready B (K.erase l) T := by
  obtain ⟨f,⟨d,hd,a⟩,far⟩ := h
  refine ⟨B.retire f st i,⟨d,hd,fun m => a (mem_of_mem_erase m)⟩,?_⟩
  rw [show K.erase l ∩ B.demands = (K ∩ B.demands).erase l by ext; simp]
  by_cases m : l ∈ K ∩ B.demands
  · have := card_erase_add_one m
    have := n.resolve_left (not_not.mpr (mem_inter.mp m).2)
    omega
  · rwa [erase_eq_of_notMem m]

theorem nextBlock (r : Rules B X) (a : Ready B K S) (h : B.room K S ≤ 5)
    (stage : B.room K S = 5 → X ∉ K ∨ Exact B) :
    ∃ l ∈ K, l ∉ B.demands ∧ ¬ B.Clear l S := by
  obtain ⟨l,hl,b⟩ := B.block r.trap a.1 a.2.1 (card_pos.mp (by have := a.2.2; omega))
  refine ⟨l,hl,fun hd => ?_,b⟩
  by_cases eq : B.room K S = 5
  · exact b (r.five K S a h (stage eq) l hl hd)
  obtain ⟨y,yK,ne⟩ := exists_mem_ne (a := l) a.2.2
  exact B.overlap r.trap hl hd ⟨y,mem_inter.mpr
    ⟨mem_erase.mpr ⟨ne,(mem_inter.mp yK).1⟩,(mem_inter.mp yK).2⟩⟩ a.1 (by omega) b

/-- A fixed X and two remaining demands require at least six contacts. -/
theorem six (r : Rules B X) (K : Finset L) (S : Finset V) (a : Ready B K S)
    (x : X ∉ K) : 6 ≤ B.room K S := by
  by_contra! h
  obtain ⟨l,hl,nd,b⟩ := nextBlock r a (by omega) (fun _ => .inl x)
  obtain ⟨w,o,u,i⟩ := r.short l nd (by rintro rfl; contradiction) S b
  have z := six r (K.erase l) (insert w S)
    (nextReady a (subset_insert _ _) i (.inl nd)) (fun m => x (mem_of_mem_erase m))
  rw [B.insert_room _ o] at z
  have := B.degree_le K w
  have := B.erase_at hl w
  have := B.three b
  have := B.erase_room hl S
  omega
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl

/-- At the last vertex added all incidences belong to live labels
or to the label that just supplied this vertex. -/
def Fresh (B : Board V L) (K J : Finset L) (v : V) : Prop :=
  ∀ l ∈ K, 0 < B.useAt l v → l ∈ J

theorem fresh (a : 4 ≤ ∑ i ∈ J, B.useAt i v) (K : Finset L) :
    Fresh B K J v := by
  intro l _ u
  by_contra out
  have := B.degree_le (insert l J) v
  rw [sum_insert out] at this
  omega

/-- A newly blocked cut must have gained a contact at the new vertex. -/
theorem gained (a : B.Clear l S) (c : ¬ B.Clear l (insert v S)) :
    0 < B.useAt l v := by
  obtain ⟨p,h⟩ := a
  by_contra! no
  apply c
  refine ⟨p,fun i w hw m => ?_⟩
  have ws : w ∈ S := by
    rcases mem_insert.mp hw with rfl | j
    · have := B.port_le l p w
      unfold Board.wt at this
      cases i <;> omega
    exact j
  obtain ⟨u,hu,e,k⟩ := h i w ws m
  exact ⟨u,mem_insert_of_mem hu,e,k⟩

/-- Follow a small cut inside a large one. Background labels were
clear before the last step of the small cut, even at the initial tip. -/
theorem replay (r : Rules B X) (K : Finset L) (S : Finset V)
    (J : Finset L) (T : Finset V) (v : V)
    (a : Ready B K (insert v S)) (b : Ready B J T)
    (st : insert v S ⊆ T) (x : X ∉ J)
    (low : ∀ l ∈ K, l ∉ B.demands → B.Clear l S) (sm : B.room K (insert v S) ≤ 5)
    (ex : Exact B) (big : B.room J T ≤ 6) (f : Fresh B K J v) : False := by
  obtain ⟨l,hl,nd,c⟩ := nextBlock r a sm (fun _ => .inr ex)
  have hj := f l hl (gained (low l hl nd) c)
  obtain ⟨w,out,u,i⟩ := r.short l nd (by rintro rfl; contradiction) _ c
  have t := B.three c
  have lt := t.trans (mono_used st l)
  have e := B.erase_room hl (insert v S)
  have g := B.erase_room hj T
  have x' : X ∉ J.erase l := fun h => x (mem_of_mem_erase h)
  have sub : insert w (insert v S) ⊆ insert w T := insert_subset_insert w st
  have a' := nextReady a (subset_insert _ _) i (.inl nd)
  have b' := nextReady b (subset_insert w _) (l := l)
    (by obtain ⟨p,hp⟩ := i; exact ⟨p,fun q h => sub (hp q h)⟩) (.inl nd)
  have need := six r _ _ b' x'
  by_cases inside : w ∈ T
  · rw [insert_eq_of_mem inside] at need
    omega
  rw [B.insert_room _ inside] at need
  have := B.erase_at hj w
  have j4 := B.degree_le J w
  have k4 := B.degree_le K w
  have := B.erase_at hl w
  have f' : Fresh B (K.erase l) (J.erase l) w := by
    intro m hm um
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1,
      fresh (B := B) (J := J) (v := w) (by omega) _ m hm um⟩
  exact replay r _ _ _ _ w a' b' sub x'
    (by intro y hy _; by_contra no; have := B.erase_room hy (insert v S); have := B.three no; omega)
    (by rw [B.insert_room _ out]; omega) ex (by rw [B.insert_room _ inside]; omega) f'
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl

variable {p : C} {m t : V}

theorem path (hd : d ∈ B.demands) (p : C) : ∃ m t, Path B d p m t := by
  obtain ⟨m,t,ne,h,g⟩ := B.path d hd p
  exact ⟨m,t,ne,by simp [Board.wt,h,g]⟩

theorem Path.mid (a : Path B d p m t) : 2 ≤ B.useAt d m := by
  have := B.port_le d p m
  rw [a.wt,ite_eq_left rfl] at this
  omega

theorem Path.tip (a : Path B d p m t) : 1 ≤ B.useAt d t := by
  have := B.port_le d p t
  rw [a.wt,ite_eq_left rfl] at this
  omega

theorem Path.inside (a : Path B d p m t) (i : m ∈ S) (j : t ∈ S) :
    B.Inside d S := by
  refine ⟨p,fun v h => ?_⟩
  by_contra out
  have e : v ≠ m := by rintro rfl; contradiction
  have f : v ≠ t := by rintro rfl; contradiction
  simp [a.wt,e,f] at h

theorem startAt {n : ℕ} (two : 2 ≤ n) (many : n + 1 ≤ B.demands.card) (hd : d ∈ B.demands)
    (a : Path B d p m t) :
    Ready B (univ.erase d) {m,t} ∧ n ≤ (univ.erase d ∩ B.demands).card ∧
    B.room (univ.erase d) {m,t} ≤ 5 ∧ B.room (univ.erase d) {t} ≤ 3 := by
  have f : B.Fixed (univ.erase d) {m,t} := by
    intro l hl
    simp at hl
    subst l
    exact a.inside (by simp) (by simp)
  have c : n ≤ (univ.erase d ∩ B.demands).card := by
    rw [show univ.erase d ∩ B.demands = B.demands.erase d by ext; simp]
    have := card_erase_add_one hd
    omega
  have h : B.room (univ.erase d) {m,t} =
      (∑ k ∈ univ.erase d, B.useAt k m) + ∑ k ∈ univ.erase d, B.useAt k t := by
    simp [Board.room, Board.used,sum_pair a.ne,sum_add_distrib]
  have g : B.room (univ.erase d) {t} = ∑ k ∈ univ.erase d, B.useAt k t := by
    simp [Board.room, Board.used]
  have := B.erase_at (mem_univ d) m
  have := B.erase_at (mem_univ d) t
  have := B.degree_le univ m
  have := B.degree_le univ t
  have := a.mid
  have := a.tip
  exact ⟨⟨f,⟨d,hd,notMem_erase _ _⟩,by omega⟩,c,by omega,by omega⟩

theorem start (many : 4 ≤ B.demands.card) (hd : d ∈ B.demands)
    (a : Path B d p m t) :
    Ready B (univ.erase d) {m,t} ∧ 3 ≤ (univ.erase d ∩ B.demands).card ∧
    B.room (univ.erase d) {m,t} ≤ 5 ∧ B.room (univ.erase d) {t} ≤ 3 := by
  exact startAt (n := 3) (by decide) many hd a

/-- Every background blocker meets the middle of an initial path.
This is immediate for a monochromatic label. -/
def Thin (B : Board V L) : Prop := ∀ l, l ∉ B.demands → ∀ v, B.useAt l v ≤ 2

/-- The incidence bound can be replaced by a local cut condition. -/
def NoStar (B : Board V L) : Prop := ∀ l, l ∉ B.demands → ∀ v, B.Clear l {v}

theorem Thin.noStar (thin : Thin B) : NoStar B := by
  intro l nd v
  by_contra c
  have h := B.three c
  simp only [Board.used,sum_singleton] at h
  have := thin l nd v
  omega

/-- The overlap lemma needs no demand inside before its first trial.
Thus even a demand guard cannot block on a single vertex alone. -/
theorem guardClear (trap : B.Trapped) (many : 2 ≤ B.demands.card)
    (hd : l ∈ B.demands) (v : V) : B.Clear l {v} := by
  by_contra c
  obtain ⟨d,h,ne⟩ := exists_mem_ne (s := B.demands) (a := l) many
  refine B.overlap trap (mem_univ l) hd
    ⟨d,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,h⟩⟩
    (by intro k hk; simp at hk) ?_ c
  simpa [Board.room,Board.used] using B.degree_le univ v

theorem singleton (trap : B.Trapped) (many : 2 ≤ B.demands.card) (free : NoStar B)
    (v : V) (l : L) : B.Clear l {v} := by
  by_cases hd : l ∈ B.demands
  · exact guardClear trap many hd v
  exact free l hd v

/-- Only short labels need to clear all singleton cuts. -/
def ShortFree (B : Board V L) (X : L) : Prop :=
  ∀ l, l ∉ B.demands → l ≠ X → ∀ v, B.Clear l {v}

theorem NoStar.short (h : NoStar B) : ShortFree B X := fun l n _ v => h l n v

/-- A vertex already paid for by a retired label other than X
cannot accommodate both an X-star and a live guard. -/
def Covered (B : Board V L) (X : L) (K : Finset L) (S : Finset V) : Prop :=
  ∀ v ∈ S, B.useAt X v ≤ 2 ∨ ∃ l ∉ K, l ≠ X ∧ 0 < B.useAt l v

theorem Covered.mono (h : Covered B X K S) (sub : J ⊆ K) : Covered B X J S := by
  intro v hv
  rcases h v hv with a|⟨l,o,n,u⟩
  · exact .inl a
  exact .inr ⟨l,fun m => o (sub m),n,u⟩

theorem Covered.add (h : Covered B X K S) (ne : l ≠ X) (u : 0 < B.useAt l v) :
    Covered B X (K.erase l) (insert v S) := by
  intro w hw
  rcases mem_insert.mp hw with rfl|m
  · exact .inr ⟨l,notMem_erase _ _,ne,u⟩
  exact h.mono (erase_subset _ _) _ m

theorem Covered.clear (h : Covered B X K S) (free : ShortFree B X)
    (k : d ∈ K) (hd : d ∈ B.demands) (t : v ∈ S) (use : 0 < B.useAt d v)
    (l : L) (nd : l ∉ B.demands) : B.Clear l {v} := by
  by_cases e : l = X
  · subst l
    by_contra b
    have n := B.three b
    simp only [Board.used,sum_singleton] at n
    rcases h v t with a|⟨y,out,ne,u⟩
    · omega
    have xd : X ≠ d := by rintro rfl; contradiction
    have yd : y ≠ d := by rintro rfl; contradiction
    have g := B.degree_le {y,X,d} v
    rw [sum_insert (by simp [ne,yd]),sum_insert (by simp [xd]),sum_singleton] at g
    omega
  exact free _ nd e v

theorem Covered.starting (r : Rules B X) (hd : d ∈ B.demands) (P : Path B d p m t) :
    Covered B X (univ.erase d) {m,t} := by
  intro v hv
  refine .inr ⟨d,notMem_erase _ _,fun e => r.bg (e ▸ hd),?_⟩
  rcases mem_insert.mp hv with rfl|h
  · exact lt_of_lt_of_le (by decide : 0 < 2) P.mid
  rw [mem_singleton.mp h]
  exact P.tip

/-- After X, a first guard cannot block even with seven contacts. -/
theorem guard (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (a : Ready B K S) (far : 3 ≤ (K ∩ B.demands).card) (x : X ∉ K)
    (cap : B.room K S ≤ 7) (cov : B.room K S = 7 → Covered B X K S ∧ Exact B) (k : d ∈ K) (hd : d ∈ B.demands)
    (block : ¬ B.Clear d S) : False := by
  have h := B.erase_room k S
  have u := B.three block
  have x' : X ∉ K.erase d := fun j => x (mem_of_mem_erase j)
  by_cases hi : 6 ≤ B.used d S
  · obtain ⟨m,t,P⟩ := path hd 0
    obtain ⟨v,hv,hv'⟩ := B.touch block 0
    have one : m ∈ S ∨ t ∈ S := by
      by_contra! z
      have e : v ≠ m := by rintro rfl; exact z.1 hv
      have f : v ≠ t := by rintro rfl; exact z.2 hv
      simp [P.wt,e,f] at hv'
    have tryOne (w : V) (i : B.Inside d (insert w S)) :
        False := by
      have z := six r _ _ (nextReady a (subset_insert _ _) i (.inr far)) x'
      by_cases j : w ∈ S
      · rw [insert_eq_of_mem j] at z
        omega
      rw [B.insert_room _ j] at z
      have := B.degree_le (K.erase d) w
      omega
    rcases one with j|j
    · exact tryOne t (P.inside (mem_insert_of_mem j) (mem_insert_self _ _))
    · exact tryOne m (P.inside (mem_insert_self _ _) (mem_insert_of_mem j))
  obtain ⟨p,low⟩ := B.low_port (n := 2) (l := d) (S := S) (by omega)
  obtain ⟨m,t,P⟩ := path hd p
  have out : m ∉ S := by
    intro j
    have z := single_le_sum (f := B.wt d p) (fun _ _ => Nat.zero_le _) j
    rw [P.wt, ite_eq_left rfl] at z
    omega
  obtain ⟨v,hv,hv'⟩ := B.touch block p
  have e : v ≠ m := by rintro rfl; contradiction
  have j : t ∈ S := by
    by_contra no
    have f : v ≠ t := by rintro rfl; contradiction
    simp [P.wt,e,f] at hv'
  have b := nextReady a (subset_insert m S)
    (P.inside (mem_insert_self _ _) (mem_insert_of_mem j)) (.inr far)
  have need := six r _ _ b x'
  rw [B.insert_room _ out] at need
  have := B.erase_at k m
  have := B.degree_le K m
  have := P.mid
  obtain ⟨a',_,cap',_⟩ := start many hd P
  have fr : Fresh B (univ.erase d) (K.erase d) m := by
    intro l hl w
    exact mem_erase.mpr ⟨(mem_erase.mp hl).1,
      fresh (B := B) (J := K) (v := m) (by omega) _ l hl w⟩
  exact replay r _ {t} _ _ m a' b (by simp [j]) x'
    (fun y _ ny => (cov (by omega)).1.clear free k hd j P.tip y ny)
    cap' (cov (by omega)).2 (by rw [B.insert_room _ out]; omega) fr

theorem eight (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (K : Finset L) (S : Finset V) (a : Ready B K S)
    (far : 3 ≤ (K ∩ B.demands).card) (x : X ∉ K)
    (cov : B.room K S = 7 → Covered B X K S ∧ Exact B) : 8 ≤ B.room K S := by
  by_contra! h
  obtain ⟨l,hl,b⟩ := B.block r.trap a.1 a.2.1 (card_pos.mp (by omega))
  have nd : l ∉ B.demands := fun hd => guard r many free a far x (by omega) cov hl hd b
  obtain ⟨w,o,u,i⟩ := r.short l nd (by rintro rfl; contradiction) S b
  have eq : K.erase l ∩ B.demands = K ∩ B.demands := by
    ext y
    by_cases e : y = l <;> simp [e,nd]
  have z := eight r many free (K.erase l) (insert w S)
    (nextReady a (subset_insert _ _) i (.inl nd)) (by rwa [eq])
    (fun m => x (mem_of_mem_erase m)) (by
      intro e
      rw [B.insert_room _ o] at e
      have := B.degree_le K w
      have := B.erase_at hl w
      have := B.three b
      have := B.erase_room hl S
      obtain ⟨good,ex⟩ := cov (by omega)
      exact ⟨good.add (fun j => x (j ▸ hl)) u,ex⟩)
  rw [B.insert_room _ o] at z
  have := B.degree_le K w
  have := B.erase_at hl w
  have := B.three b
  have := B.erase_room hl S
  omega
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl

/-- Grow until the first obstruction by X. -/
theorem reach (r : Rules B X) (K : Finset L) (S : Finset V) (a : Ready B K S)
    (far : 3 ≤ (K ∩ B.demands).card) (sm : B.room K S ≤ 5)
    (cov : Covered B X K S) (exactAt : B.room K S = 5 → Exact B) :
    ∃ J T, Ready B J T ∧ 3 ≤ (J ∩ B.demands).card ∧
      X ∈ J ∧ ¬ B.Clear X T ∧ B.room J T ≤ B.room K S ∧ Covered B X J T := by
  obtain ⟨l,hl,nd,b⟩ := nextBlock r a sm (fun e => .inr (exactAt e))
  by_cases e : l = X
  · subst l
    exact ⟨K,S,a,far,hl,b,le_rfl,cov⟩
  obtain ⟨w,o,u,i⟩ := r.short l nd e S b
  have eq : K.erase l ∩ B.demands = K ∩ B.demands := by
    ext y
    by_cases h : y = l <;> simp [h,nd]
  have bound : B.room (K.erase l) (insert w S) ≤ B.room K S := by
    rw [B.insert_room _ o]
    have := B.degree_le K w
    have := B.erase_at hl w
    have := B.three b
    have := B.erase_room hl S
    omega
  obtain ⟨J,T,j,t,z,c,h,good⟩ := reach r (K.erase l) (insert w S)
    (nextReady a (subset_insert _ _) i (.inl nd)) (by rwa [eq]) (bound.trans sm)
    (cov.add e u) (fun _ => exactAt (by omega))
  exact ⟨J,T,j,t,z,c,h.trans bound,good⟩
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl

variable {D : Finset V}

/-- X has one internal edge and one waiting edge D. The latter can
still be left outside, or both its ends can be brought in. -/
structure Wait (B : Board V L) (X : L) (K : Finset L) (S D : Finset V) : Prop where
  ready : Ready B (insert X K) S
  gone : X ∉ K
  size : D.card = 2
  sep : Disjoint S D
  edge : ∀ w ∈ D, 1 ≤ B.useAt X w
  off : ∀ T, S ⊆ T → Disjoint T D → B.Clear X T
  on : B.Inside X (S ∪ D)

theorem Wait.total (a : Wait B X K S D) : B.room K D ≤ 6 := by
  have h (w) (hw : w ∈ D) : (∑ l ∈ K, B.useAt l w) ≤ 3 := by
    have z := B.degree_le (insert X K) w
    rw [sum_insert a.gone] at z
    have := a.edge w hw
    omega
  have z := sum_le_sum h
  rw [sum_comm,sum_const,a.size] at z
  exact z

theorem Wait.more (a : Wait B X K S D) (st : S ⊆ T) (g : Disjoint T D)
    (n : l ∉ B.demands ∨ 3 ≤ (insert X K ∩ B.demands).card)
    (hl : l ∈ K) (i : B.Inside l T) : Wait B X (K.erase l) T D := by
  have ne : X ≠ l := by rintro rfl; exact a.gone hl
  have h := nextReady a.ready st i n
  rw [erase_insert_of_ne ne] at h
  obtain ⟨p,u⟩ := a.on
  exact ⟨h,fun m => a.gone (mem_of_mem_erase m),a.size,g,a.edge,
    fun _ e => a.off _ (st.trans e),p,fun v hv => union_subset_union st
      (Subset.refl D) (u v hv)⟩

theorem Wait.done (a : Wait B X K S D) (r : Rules B X)
    (n : l ∉ B.demands ∨ 3 ≤ (insert X K ∩ B.demands).card)
    (_hl : l ∈ K) (i : B.Inside l (S ∪ D)) : Ready B (K.erase l) (S ∪ D) := by
  have h := nextReady a.ready subset_union_left a.on (.inl r.bg)
  rw [erase_insert a.gone] at h
  have eq : insert X K ∩ B.demands = K ∩ B.demands := by
    ext y
    by_cases e : y = X <;> simp [e,r.bg]
  rw [eq] at n
  exact nextReady h (Subset.refl _) i n

theorem merge (dis : Disjoint S D) (K : Finset L) :
    B.room K (S ∪ D) = B.room K S + B.room K D := by
  simp only [Board.room,Board.used,sum_union dis,sum_add_distrib]

theorem Wait.block (a : Wait B X K S D) (r : Rules B X) :
    ∃ l ∈ K, ¬ B.Clear l S := by
  obtain ⟨l,hl,b⟩ := B.block r.trap a.ready.1 a.ready.2.1
    (card_pos.mp (by have := a.ready.2.2; omega))
  rcases mem_insert.mp hl with e|h
  · subst l
    exact (b (a.off S (Subset.refl _) a.sep)).elim
  exact ⟨l,h,b⟩

theorem Wait.far (a : Wait B X K S D) (r : Rules B X) : 2 ≤ (K ∩ B.demands).card := by
  have h := a.ready.2.2
  rwa [show insert X K ∩ B.demands = K ∩ B.demands by
    ext y; by_cases e : y = X <;> simp [e,r.bg]] at h

/-- With a waiting edge, either reach a guard or pay for both ends.
The last step spends at least three inside and one on D. -/
theorem drift (r : Rules B X) (K : Finset L) (S : Finset V) (a : Wait B X K S D) :
    (∃ J T, Ready B J T ∧ X ∉ J ∧ J ∩ B.demands = K ∩ B.demands ∧
      B.room J T + 4 ≤ B.room K S + B.room K D ∧
      (Covered B X K S → (∀ v ∈ D, B.useAt X v ≤ 2) → Covered B X J T)) ∨
    (∃ J T d, Wait B X J T D ∧ J ⊆ K ∧ J ∩ B.demands = K ∩ B.demands ∧
      B.room J T ≤ B.room K S ∧ d ∈ J ∧ d ∈ B.demands ∧ ¬ B.Clear d T ∧
      (Covered B X K S → Covered B X J T)) := by
  obtain ⟨l,hl,c⟩ := a.block r
  by_cases nd : l ∈ B.demands
  · exact .inr ⟨K,S,l,a,Subset.refl _,rfl,le_rfl,hl,nd,c,id⟩
  have eq : K.erase l ∩ B.demands = K ∩ B.demands := by
    ext y; by_cases e : y = l <;> simp [e,nd]
  obtain ⟨w,o,u,i⟩ := r.short l nd (by rintro rfl; exact a.gone hl) S c
  have := B.three c
  have := B.erase_room hl S
  have := B.erase_room hl D
  by_cases h : w ∈ D
  · have z := single_le_sum (f := B.useAt l) (fun _ _ => Nat.zero_le _) h
    change B.useAt l w ≤ B.used l D at z
    have ins : B.Inside l (S ∪ D) := by
      obtain ⟨p,hp⟩ := i
      exact ⟨p,fun y hy => insert_subset (mem_union_right _ h) subset_union_left (hp y hy)⟩
    exact .inl ⟨_,_,a.done r (.inl nd) hl ins,fun g => a.gone (mem_of_mem_erase g),
      eq,by rw [merge a.sep]; omega,by
        intro h d v hv
        exact (mem_union.mp hv).elim (h.mono (erase_subset _ _) v) (fun m => .inl (d v m))⟩
  have b := a.more (subset_insert w _) (by simp [h,a.sep]) (.inl nd) hl i
  have le : B.room (K.erase l) (insert w S) ≤ B.room K S := by
    rw [B.insert_room _ o]
    have := B.erase_at hl w
    have := B.degree_le K w
    omega
  have step (c : Covered B X K S) := c.add (l := l) (fun y => a.gone (y ▸ hl)) u
  rcases drift r _ _ b with ⟨J,T,j,x,e,z,g⟩ | ⟨J,T,d,j,s,e,z,k,hd,bl,g⟩
  · exact .inl ⟨J,T,j,x,e.trans eq,by omega,fun c => g (step c)⟩
  · exact .inr ⟨J,T,d,j,s.trans (erase_subset _ _),e.trans eq,z.trans le,k,hd,bl,
      fun c => g (step c)⟩
termination_by K.card
decreasing_by exact card_erase_lt_of_mem hl

theorem addTwo {i j : C} (ne : i ≠ j) (d : L) (v : V) :
    B.wt d i v + B.wt d j v ≤ B.useAt d v := by
  have e := add_sum_erase univ (fun p => B.wt d p v) (mem_univ j)
  have h := single_le_sum (s := univ.erase j) (f := fun p => B.wt d p v)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ i⟩)
  unfold Board.useAt
  omega

theorem tips (ex : Exact B) (hd : d ∈ B.demands)
    {q u : C → V} (P : ∀ i, Path B d i (q i) (u i)) : Function.Injective u := by
  intro i j e
  by_contra ne
  have z := addTwo (B := B) ne d (u i)
  rw [(P i).wt,(P j).wt,ite_eq_left rfl,ite_eq_left e] at z
  have h := ex d hd i _ _ (P i)
  simp only [Board.room,Board.used,sum_pair (P i).ne,sum_add_distrib] at h
  have := B.degree_le univ (q i)
  have := B.degree_le univ (u i)
  have := B.erase_at (mem_univ d) (q i)
  have := B.erase_at (mem_univ d) (u i)
  have := (P i).mid
  omega

/-- Outside middles offer trials. A hit lies on the waiting edge. -/
structure Trials (B : Board V L) (d : L) (S D : Finset V) where
  q : C → V
  u : C → V
  path : ∀ i, Path B d i (q i) (u i)
  safe : Finset C
  hit : Finset C
  free : ∀ i ∈ safe, q i ∉ S ∧ q i ∉ D ∧ u i ∈ S
  paid : ∀ i ∈ hit, q i ∈ D ∧ u i ∈ S
  count : 6 ≤ B.used d S + safe.card + hit.card
  two : hit.card ≤ 2
  spend : 2 * hit.card ≤ B.used d D
  one : (∃ w ∈ D, B.useAt d w ≤ 1) →
    hit.card ≤ 1

theorem trialsAt (size : D.card ≤ 2) (le : ∀ w ∈ D, B.useAt d w ≤ 3)
    (hd : d ∈ B.demands) (c : ¬ B.Clear d S) : Nonempty (Trials B d S D) := by
  choose q u P using path hd
  let H := univ.filter fun i => q i ∉ S
  let A := H.filter fun i => q i ∈ D
  let F := H.filter fun i => q i ∉ D
  have t (i) (hi : i ∈ H) : u i ∈ S := by
    obtain ⟨v,hv,w⟩ := B.touch c i
    have e : v ≠ q i := by rintro rfl; exact (mem_filter.mp hi).2 hv
    by_contra no
    have f : v ≠ u i := by rintro rfl; contradiction
    simp [(P i).wt,e,f] at w
  have inj : Set.InjOn q A := by
    intro i hi j _ e
    by_contra ne
    have z := addTwo (B := B) ne d (q i)
    rw [(P i).wt,(P j).wt,ite_eq_left rfl,ite_eq_left e] at z
    have := le _ (mem_filter.mp hi).2
    omega
  have sub : A.image q ⊆ D := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hi).2
  have eq := card_image_of_injOn inj
  refine ⟨q,u,P,F,A,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h,o⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp h).2,o,t i h⟩
  · intro i hi
    obtain ⟨h,o⟩ := mem_filter.mp hi
    exact ⟨o,t i h⟩
  · have part : A.card + F.card = H.card := card_filter_add_card_filter_not _
    have g (i : C) (_ : i ∈ univ) :
        2 ≤ (∑ w ∈ S, B.wt d i w) + (if i ∈ H then 1 else 0) := by
      by_cases h : q i ∈ S
      · have := single_le_sum (f := B.wt d i) (fun _ _ => Nat.zero_le _) h
        rw [(P i).wt,ite_eq_left rfl] at this
        omega
      have y : i ∈ H := by simp [H,h]
      have := single_le_sum (f := B.wt d i) (fun _ _ => Nat.zero_le _) (t i y)
      rw [(P i).wt,ite_eq_left rfl] at this
      rw [ite_eq_left y]
      omega
    have z := sum_le_sum g
    rw [sum_add_distrib,sum_comm,← sum_filter,sum_const,sum_const] at z
    simp [show Fintype.card C = 3 from rfl] at z
    unfold Board.used Board.useAt
    omega
  · have := card_le_card sub
    omega
  · have h := sum_le_sum_of_subset (f := B.useAt d) sub
    rw [sum_image inj] at h
    have z := sum_le_sum (s := A) (fun i _ => (P i).mid)
    simp at z
    unfold Board.used
    omega
  · rintro ⟨w,hw,h⟩
    have out : w ∉ A.image q := by
      intro j
      obtain ⟨i,_,rfl⟩ := mem_image.mp j
      have := (P i).mid
      omega
    have := card_lt_card (show A.image q ⊂ D from ⟨sub,fun j => out (j hw)⟩)
    omega

theorem trials (a : Wait B X K S D) (hd : d ∈ B.demands)
    (k : d ∈ K) (c : ¬ B.Clear d S) : Nonempty (Trials B d S D) := by
  apply trialsAt a.size.le _ hd c
  intro w hw
  have z := B.degree_le (insert X K) w
  rw [sum_insert a.gone] at z
  have := B.erase_at k w
  have := a.edge w hw
  omega

/-- Each middle with both spare slots live forces a live contact
at its own tip. Distinct tips make the charges disjoint. -/
theorem Trials.charge (A : Trials B d S D) (trap : B.Trapped) (many : 4 ≤ B.demands.card)
    (free : ShortFree B X) (ex : Exact B) (hd : d ∈ B.demands) (k : d ∈ K)
    (cov : Covered B X K S)
    (full : ∀ i ∈ A.safe, 2 ≤ ∑ l ∈ K.erase d, B.useAt l (A.q i)) :
    A.safe.card ≤ B.room (K.erase d) S := by
  have each (i) (hi : i ∈ A.safe) :
      1 ≤ ∑ l ∈ K.erase d, B.useAt l (A.u i) := by
    have P := A.path i
    obtain ⟨a,_,_,_⟩ := start many hd P
    obtain ⟨l,hl,c⟩ := B.block trap a.1 a.2.1 (card_pos.mp (by have := a.2.2; omega))
    have z := B.three c
    simp only [Board.used,sum_pair P.ne] at z
    have clear : B.Clear l {A.u i} := by
      by_cases n : l ∈ B.demands
      · exact guardClear trap (by omega) n _
      exact cov.clear free k hd (A.free i hi).2.2 P.tip l n
    have atMid := gained (v := A.q i) clear c
    have cap := B.degree_le univ (A.q i)
    have use := B.erase_at (mem_univ d) (A.q i)
    have sub := single_le_sum (f := fun y => B.useAt y (A.q i)) (fun _ _ => Nat.zero_le _) hl
    have := B.erase_at k (A.q i)
    have := full i hi
    have := P.mid
    have live := fresh (B := B) (J := K) (v := A.q i) (by omega) _ l hl (by omega)
    exact Nat.le_trans (by omega : 1 ≤ B.useAt l (A.u i)) (single_le_sum
      (f := fun y => B.useAt y (A.u i)) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨(mem_erase.mp hl).1,live⟩))
  have sub : A.safe.image A.u ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (A.free i hi).2.2
  have h := sum_le_sum_of_subset (f := fun w => ∑ l ∈ K.erase d, B.useAt l w) sub
  rw [sum_image (tips ex hd A.path).injOn] at h
  have z := sum_le_sum each
  simp at z
  unfold Board.room Board.used
  rw [sum_comm]
  exact z.trans h

def Loaded (B : Board V L) (K : Finset L) (D : Finset V) : Prop :=
  B.room K D ≤ 4 ∧ ∃ w ∈ D, (∑ l ∈ K, B.useAt l w) ≤ 1

/-- Two demands outside, still waiting. In the four-contact case
one end of D already carries a retired middle. -/
theorem second (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (a : Wait B X K S D) (cap : B.room K S ≤ 4)
    (eq : B.room K S = 4 → Exact B ∧ Loaded B K D)
    (cov : B.room K S = 4 → Covered B X K S) : False := by
  rcases drift r K S a with ⟨J,T,j,x,_,h,_⟩|⟨J,T,d,j,sub,_,h,k,hd,c,grow⟩
  · have := six r _ _ j x
    have := a.total
    by_cases e : B.room K S = 4
    · have := (eq e).2.1
      omega
    omega
  obtain ⟨A⟩ := trials j hd k c
  have g := B.three c
  have e := B.erase_room k T
  have count := A.count
  have two := A.two
  have one (z : B.room K S = 4) : A.hit.card ≤ 1 := by
    obtain ⟨w,hw,t⟩ := (eq z).2.2
    have := single_le_sum (f := fun y => B.useAt y w) (fun _ _ => Nat.zero_le _) (sub k)
    exact A.one ⟨w,hw,by omega⟩
  have n : 0 < A.safe.card := by
    by_cases z : B.room K S = 4
    · have := one z
      omega
    omega
  have trial (i) (hi : i ∈ A.safe) :
      3 ≤ (∑ l ∈ J.erase d, B.useAt l (A.q i)) + B.room (J.erase d) T := by
    obtain ⟨o,w,t⟩ := A.free i hi
    have pre := j.ready
    have ins := (A.path i).inside (S := insert (A.q i) T)
      (mem_insert_self _ _) (mem_insert_of_mem t)
    have fix := B.retire pre.1 (subset_insert _ _) ins
    have ne : X ≠ d := by rintro rfl; exact r.bg hd
    rw [erase_insert_of_ne ne] at fix
    have far : (insert X (J.erase d) ∩ B.demands).Nonempty := by
      have := j.far r
      obtain ⟨y,hy,b⟩ := exists_mem_ne (s := J ∩ B.demands) (a := d) (by omega)
      exact ⟨y,mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
        ⟨b,(mem_inter.mp hy).1⟩),(mem_inter.mp hy).2⟩⟩
    obtain ⟨l,hl,z⟩ := B.block r.trap fix ⟨d,hd,by simp [ne.symm]⟩ far
    rcases mem_insert.mp hl with h'|h'
    · subst l
      exact (z (j.off _ (subset_insert _ _) (by simp [w,j.sep]))).elim
    have := B.three z
    have u := B.erase_room h' (insert (A.q i) T)
    rw [B.insert_room (J.erase d) o] at u
    omega
  obtain ⟨i,hi⟩ := card_pos.mp n
  have := trial i hi
  have := (A.path i).mid
  have := B.degree_le J (A.q i)
  have := B.erase_at k (A.q i)
  have z : B.room K S = 4 := by omega
  have := one z
  have := A.charge r.trap many free (eq z).1 hd k (grow (cov z)) (fun y hy => by have := trial y hy; omega)
  omega

theorem first (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (a : Wait B X K S D) (far : 3 ≤ (K ∩ B.demands).card)
    (cap : B.room K S ≤ 5) (eq : B.room K S = 5 → Exact B)
    (cov : B.room K S = 5 → Covered B X K S) : False := by
  rcases drift r K S a with ⟨J,T,j,x,f,h,grow⟩|⟨J,T,d,j,_,f,h,k,hd,c,grow⟩
  · have := a.total
    have good (e : B.room J T = 7) : Covered B X J T := by
      apply grow (cov (by omega))
      intro v hv
      have upper := sum_le_sum (s := D) (fun w _ => B.degree_le (insert X K) w)
      simp only [sum_const,a.size] at upper
      rw [sum_comm] at upper
      change B.room (insert X K) D ≤ 8 at upper
      have sum : B.room (insert X K) D = B.used X D + B.room K D :=
        sum_insert a.gone
      have u := single_le_sum (f := B.useAt X) (fun _ _ => Nat.zero_le _) hv
      change B.useAt X v ≤ B.used X D at u
      omega
    have := eight r many free J T j (by rwa [f]) x (fun e => ⟨good e,eq (by omega)⟩)
    omega
  obtain ⟨A⟩ := trials j hd k c
  have g := B.three c
  have e := B.erase_room k T
  have count := A.count
  have total := j.total
  have pay := A.spend
  have ed := B.erase_room k D
  have three : 3 ≤ (insert X J ∩ B.demands).card := by
    rw [show insert X J ∩ B.demands = J ∩ B.demands by
      ext y; by_cases z : y = X <;> simp [z,r.bg],f]
    exact far
  have hit (p : 0 < A.hit.card) : 6 ≤ B.room (J.erase d) T + B.room (J.erase d) D := by
    obtain ⟨i,hi⟩ := card_pos.mp p
    obtain ⟨z,t⟩ := A.paid i hi
    have b := j.done r (.inr three) k
      ((A.path i).inside (mem_union_right T z) (mem_union_left D t))
    have := six r _ _ b (fun h => j.gone (mem_of_mem_erase h))
    rwa [merge j.sep] at this
  have n : 0 < A.safe.card := by
    by_cases p : 0 < A.hit.card
    · have := hit p
      omega
    omega
  have trial (i) (hi : i ∈ A.safe) :
      4 ≤ (∑ l ∈ J.erase d, B.useAt l (A.q i)) + B.room (J.erase d) T ∧
      A.hit.card = 0 := by
    obtain ⟨o,w,t⟩ := A.free i hi
    have b := j.more (subset_insert (A.q i) _) (by simp [w,j.sep]) (.inr three) k
      ((A.path i).inside (mem_insert_self _ _) (mem_insert_of_mem t))
    have := B.degree_le J (A.q i)
    have := B.erase_at k (A.q i)
    have := (A.path i).mid
    by_contra no
    refine second r many free b (by rw [B.insert_room _ o]; omega) ?_ ?_
    · intro z
      rw [B.insert_room _ o] at z
      have p : 0 < A.hit.card := by omega
      obtain ⟨y,hy⟩ := card_pos.mp p
      have w' := (A.paid y hy).1
      have t' := B.degree_le (insert X J) (A.q y)
      rw [sum_insert j.gone] at t'
      have := B.erase_at k (A.q y)
      have := j.edge _ w'
      have := (A.path y).mid
      exact ⟨eq (by omega),by omega,_,w',by omega⟩
    intro z
    rw [B.insert_room _ o] at z
    exact (grow (cov (by omega))).add (l := d) (fun e => j.gone (e ▸ k))
      (lt_of_lt_of_le (by decide : 0 < 2) (A.path i).mid)
  obtain ⟨i,hi⟩ := card_pos.mp n
  obtain ⟨lo,none⟩ := trial i hi
  have := (A.path i).mid
  have := B.degree_le J (A.q i)
  have := B.erase_at k (A.q i)
  have := A.charge r.trap many free (eq (by omega)) hd k (grow (cov (by omega))) (fun y hy => by
    have := (trial y hy).1
    omega)
  omega

/-- Two ordinary loopless edges per port, one per coordinate. -/
def Double (B : Board V L) (X : L) : Prop :=
  ∀ p i, ∃ u v, u ≠ v ∧ ∀ w, 0 < B.mark X p w i ↔ w = u ∨ w = v

theorem splitPort (dbl : Double B X) (c : ¬ B.Clear X S) (low : B.used X S ≤ 5) :
    ∃ w D, w ∉ S ∧ D.card = 2 ∧ Disjoint S D ∧
      1 ≤ B.useAt X w ∧ (w ∈ D → 2 ≤ B.useAt X w) ∧
      (∀ v ∈ D, 1 ≤ B.useAt X v) ∧ B.Inside X (insert w S ∪ D) ∧
      ∀ T, insert w S ⊆ T → Disjoint T D → B.Clear X T := by
  obtain ⟨p,hp⟩ := B.low_port (l := X) (S := S) (n := 2) (by omega)
  unfold Board.Clear at c
  push Not at c
  obtain ⟨i,z,hz,a,b⟩ := c p
  obtain ⟨x,y,xy,h⟩ := dbl p i
  obtain ⟨w,ne,edge⟩ : ∃ w, w ≠ z ∧ ∀ v, 0 < B.mark X p v i ↔ v = z ∨ v = w := by
    rcases (h z).mp a with rfl|rfl
    · exact ⟨y,xy.symm,h⟩
    · exact ⟨x,xy,fun v => (h v).trans or_comm⟩
  have hit := (edge w).mpr (.inr rfl)
  have out : w ∉ S := fun m => by have := b w m ne; omega
  obtain ⟨u,v,uv,g⟩ := dbl p (!i)
  let D : Finset V := {u,v}
  have mem (q : V) : q ∈ D ↔ 0 < B.mark X p q (!i) := by simp [D,g]
  have dis : Disjoint S D := by
    refine disjoint_left.mpr ?_
    intro q hq qd
    have s := (mem q).mp qd
    by_cases e : q = z
    · subst q
      have := single_le_sum (f := B.wt X p) (fun _ _ => Nat.zero_le _) hz
      unfold Board.wt at *
      cases i <;> simp at s <;> omega
    have := sum_le_sum_of_subset (f := B.wt X p)
      (show ({q,z} : Finset V) ⊆ S from insert_subset hq (singleton_subset_iff.mpr hz))
    rw [sum_pair e] at this
    unfold Board.wt at *
    cases i <;> simp at s <;> omega
  refine ⟨w,D,out,by simp [D,uv],dis,?_,?_,?_,?_,?_⟩
  · have := B.port_le X p w
    unfold Board.wt at this
    cases i <;> omega
  · intro hw
    have := B.port_le X p w
    have z' := (mem w).mp hw
    unfold Board.wt at this
    cases i <;> simp at z' <;> omega
  · intro q hq
    have := B.port_le X p q
    have z' := (mem q).mp hq
    unfold Board.wt at this
    cases i <;> simp at z' <;> omega
  · refine ⟨p,fun q hq => ?_⟩
    by_cases m : q ∈ D
    · exact mem_union_right _ m
    have e : 0 < B.mark X p q i := by
      have := mt (mem q).mpr m
      unfold Board.wt at hq
      cases i <;> simp at this <;> omega
    rcases (edge q).mp e with rfl|rfl <;> simp [hz]
  · intro T st dt
    refine ⟨p,?_⟩
    intro j q hq t
    have eq : j = i := by
      by_contra n
      have s : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
      subst j
      exact disjoint_left.mp dt hq ((mem q).mpr t)
    subst j
    rcases (edge q).mp t with e|e
    · subst q
      exact ⟨w,st (mem_insert_self _ _),ne,hit⟩
    · subst q
      exact ⟨z,st (mem_insert_of_mem hz),ne.symm,a⟩

theorem cross (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (dbl : Double B X) (a : Ready B K S) (far : 3 ≤ (K ∩ B.demands).card)
    (cap : B.room K S ≤ 5) (eq : B.room K S = 5 → Exact B)
    (cov : Covered B X K S) : False := by
  obtain ⟨J,T,j,f,x,c,h,good⟩ := reach r _ _ a far cap cov eq
  have e := B.erase_room x T
  have g := B.three c
  obtain ⟨w,D,o,sz,dis,u,tw,ed,on,off⟩ := splitPort dbl c (by omega)
  have out := notMem_erase X J
  have far' : 3 ≤ (J.erase X ∩ B.demands).card := by
    rwa [show J.erase X ∩ B.demands = J ∩ B.demands by
      ext y; by_cases z : y = X <;> simp [z,r.bg]]
  have := B.erase_at x w
  have := B.degree_le J w
  by_cases m : w ∈ D
  · rw [show insert w T ∪ D = T ∪ D by ext v; simp; grind] at on
    have z := eight r many free _ _ (nextReady j subset_union_left on (.inl r.bg)) far' out
    suffices clear : B.room (J.erase X) (T ∪ D) = 7 → Covered B X (J.erase X) (T ∪ D) ∧ Exact B by
      have n := z clear
      rw [merge dis] at n
      have bound := sum_le_sum (s := D) (fun v _ => B.degree_le J v)
      rw [sum_comm,sum_const,sz] at bound
      change B.room J D ≤ 8 at bound
      have := B.erase_room x D
      have lower := sum_le_sum (s := D.erase w) (fun v hv => ed v (mem_of_mem_erase hv))
      rw [sum_const,card_erase_of_mem m,sz] at lower
      change 1 ≤ ∑ v ∈ D.erase w, B.useAt X v at lower
      have cost : B.used X D = B.useAt X w + ∑ v ∈ D.erase w, B.useAt X v :=
        (add_sum_erase _ _ m).symm
      have := tw m
      omega
    intro same
    rw [merge dis] at same
    obtain ⟨y,hy⟩ := card_eq_one.mp
      (show (D.erase w).card = 1 by have := card_erase_add_one m; omega)
    have dy := insert_erase m
    rw [hy] at dy
    have yy : y ∈ D := dy ▸ (by simp : y ∈ ({w,y} : Finset V))
    have ne : w ≠ y := by rintro rfl; simp [← dy] at sz
    have := tw m
    have := ed y yy
    have := B.erase_at x y
    have := B.degree_le J y
    rw [← dy] at same
    simp only [Board.room,Board.used,sum_pair ne,sum_add_distrib] at same
    change B.room (J.erase X) T + ((∑ l ∈ J.erase X, B.useAt l w) +
        ∑ l ∈ J.erase X, B.useAt l y) = 7 at same
    refine ⟨?_,eq (by omega)⟩
    intro v hv
    rcases mem_union.mp hv with a|b
    · exact (good.mono (erase_subset _ _)) _ a
    rw [← dy] at b
    left
    rcases mem_insert.mp b with rfl|b
    · omega
    rw [mem_singleton.mp b]
    omega
  have ready : Ready B (insert X (J.erase X)) (insert w T) := by
    rw [insert_erase x]
    refine ⟨?_,j.2⟩
    intro l hl
    obtain ⟨p,hp⟩ := j.1 l hl
    exact ⟨p,fun v hv => mem_insert_of_mem (hp v hv)⟩
  have waiting : Wait B X (J.erase X) (insert w T) D :=
    ⟨ready,out,sz,by simp [m,dis],ed,off,on⟩
  refine first r many free waiting far' (by rw [B.insert_room _ o]; omega)
    (fun z => eq (by rw [B.insert_room _ o] at z; omega)) ?_
  intro z v hv
  rw [B.insert_room _ o] at z
  rcases mem_insert.mp hv with rfl|b
  · left; omega
  exact good.mono (erase_subset X J) v b

theorem impossible (r : Rules B X) (many : 4 ≤ B.demands.card) (free : ShortFree B X)
    (dbl : Double B X) : False := by
  have ex : Exact B := by
    intro d hd p m t P
    obtain ⟨a,f,h,_⟩ := start many hd P
    by_contra bad
    exact cross r many free dbl a f h (fun e => (bad e).elim) (Covered.starting r hd P)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < B.demands.card by omega)
  obtain ⟨m,t,P⟩ := path hd 0
  obtain ⟨a,f,h,_⟩ := start many hd P
  exact cross r many free dbl a f h (fun _ => ex) (Covered.starting r hd P)

/-- Background marks come from loopless edges. -/
def Paired (B : Board V L) : Prop :=
  ∀ l, l ∉ B.demands → ∀ p i v, 0 < B.mark l p v i →
    ∃ w, w ≠ v ∧ 0 < B.mark l p w i

theorem shortStep (paired : Paired B) (nd : l ∉ B.demands) (light : B.Light l)
    (c : ¬ B.Clear l S) : ∃ w ∉ S, 1 ≤ B.useAt l w ∧ B.Inside l (insert w S) := by
  obtain ⟨p,x,y,s⟩ := light
  unfold Board.Clear at c
  push Not at c
  obtain ⟨i,v,hv,a,b⟩ := c p
  obtain ⟨w,ne,h⟩ := paired l nd p i v a
  have out : w ∉ S := fun hw => by have := b w hw ne; omega
  have u : 0 < B.wt l p w := by unfold Board.wt; cases i <;> omega
  have z : 0 < B.wt l p v := by unfold Board.wt; cases i <;> omega
  refine ⟨w,out,u.trans_le (B.port_le l p w),p,fun q hq => ?_⟩
  have alt : q = w ∨ q = v := by
    rcases s w u with rfl|rfl <;> rcases s v z with rfl|rfl <;>
      rcases s q hq with rfl|rfl <;> simp_all
  rcases alt with rfl|rfl <;> simp [hv]

/-- The target z may have arbitrarily many short labels. Only X can
survive full. In particular choose z = 1 when the palettes of the
two full extras are {0} and {1,2} and Z mixes 0 and 1. -/
theorem target (D : Scene V L) (z : C) (X : L)
    (unique : ∀ l, D.Extra l → ¬ D.palette l z → l = X)
    (dbl : Double (D.board z) X) (free : ShortFree (D.board z) X) (paired : Paired (D.board z))
    (five : (D.board z).Trapped → Five (D.board z)) :
    ∃ K S, (D.board z).Separates K S := by
  by_contra! trap
  have full (l) (nd : l ∉ (D.board z).demands) (hard : ¬ (D.board z).Light l) : l = X := by
    obtain ⟨six,miss⟩ := D.heavy z l nd hard
    apply unique l ⟨six,?_,⟨z,miss⟩⟩ miss
    intro w hw
    exact nd (((D.guard w l hw).2 z).mp miss ▸ hw)
  by_cases all : (D.board z).LightBackground
  · obtain ⟨K,S,h⟩ := (D.board z).separate all (D.many z)
    exact trap K S h
  unfold Board.LightBackground at all
  push Not at all
  obtain ⟨l,nd,hard⟩ := all
  have bg : X ∉ (D.board z).demands := full l nd hard ▸ nd
  refine impossible ⟨trap,fun K S a h _ => five trap K S a h,bg,?_⟩ (D.many z) free dbl
  intro k nk ne S c
  exact shortStep paired nk (by by_contra h; exact ne (full k nk h)) c

/-- At most 106 rows force the twelve ordinary guards and two
full extras, with at most four spare rows. A terminal with five
uses increases the guard count on both other boards. -/
theorem boundary (rows terminals guards extras spare : ℕ)
    (cap : rows ≤ 106) (account : terminals + 6 * (guards + extras) + spare = rows)
    (t : 15 ≤ terminals) (s : terminals ≤ 18) (g : 12 ≤ guards) (e : 2 ≤ extras)
    (more : terminals < 18 → 14 ≤ guards) :
    terminals = 18 ∧ guards = 12 ∧ extras = 2 ∧ spare ≤ 4 := by omega

theorem order (rows stationary selectors : ℕ) (h : 107 ≤ rows)
    (pairs : rows ≤ 3 * stationary - 3) (slots : rows ≤ 6 * selectors) :
    37 ≤ stationary ∧ 18 ≤ selectors ∧ 55 ≤ stationary + selectors := by omega

#print axioms singleton
#print axioms replay
#print axioms eight
#print axioms first
#print axioms impossible
#print axioms target
#print axioms boundary
#print axioms order

end TripleReplay
