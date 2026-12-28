import Layer

/-! A width obstruction with restricted support. The grid test
uses only occupied wires, so it also allows a slide in one step. -/
namespace Reopen.Grid
open Finset Function
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ}
abbrev I (n : ℕ) := Fin (n+1)
abbrev Cell (n : ℕ) := I n × I n
abbrev State (V : Type) := V → Option C

structure Board (V : Type) (n : ℕ) where
  owner : V → Cell n
  east : Cell n → V
  south : Cell n → V
  horizontal : ∀ p, owner (east p) = p
  vertical : ∀ p, owner (south p) = p
  different : ∀ p, east p ≠ south p

noncomputable def blanks (h : State V) := univ.filter fun v => h v = none

def Clear (B : Board V n) (h : State V) (p : Cell n) :=
  ∀ v, B.owner v = p → h v ≠ none

/-- At most one low changes from one occupied color to another.
Deleting and filling blanks in the same move is allowed. -/
def Step (h k : State V) :=
  ∀ u v, u ≠ v → h u ≠ none → k u ≠ none → h v ≠ none → k v ≠ none →
    h u = k u ∨ h v = k v

structure Sound (B : Board V n) (h : State V) : Prop where
  phase : ∀ p, Clear B h p → (h (B.east p) = some 0 ↔ h (B.south p) = some 1)
  across : ∀ (i : I n) (j : Fin n), Clear B h (i,j.castSucc) → Clear B h (i,j.succ) →
    h (B.east (i,j.castSucc)) = h (B.east (i,j.succ))
  down : ∀ (i : Fin n) (j : I n), Clear B h (i.castSucc,j) → Clear B h (i.succ,j) →
    h (B.south (i.castSucc,j)) = h (B.south (i.succ,j))

def White (B : Board V n) (h : State V) :=
  ∀ i, (∀ j, Clear B h (i,j)) → ∀ j, h (B.east (i,j)) = some 0

def Narrow (B : Board V n) (h : State V) := Sound B h ∧ (blanks h).card ≤ n

variable {B : Board V n} {h k : State V}

theorem lines (b : (blanks h).card ≤ n) (B : Board V n) :
    (∃ i, ∀ j, Clear B h (i,j)) ∧ (∃ j, ∀ i, Clear B h (i,j)) := by
  have miss (f : Cell n → I n) : ∃ i, ∀ p, f p = i → Clear B h p := by
    have lt := (card_image_le (s := blanks h) (f := f ∘ B.owner)).trans b
    obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ((blanks h).image (f ∘ B.owner)).card < (univ : Finset (I n)).card by
        rw [card_univ,Fintype.card_fin]; omega)
    refine ⟨i,?_⟩
    intro p eq v own hole
    exact out (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hole⟩,by simp [own,eq]⟩)
  obtain ⟨i,r⟩ := miss Prod.fst
  obtain ⟨j,c⟩ := miss Prod.snd
  exact ⟨⟨i,fun _ => r _ rfl⟩,⟨j,fun _ => c _ rfl⟩⟩

omit [Fintype V] in
theorem sameLine {α : Type} (f : I n → α) (a : ∀ i : Fin n, f i.castSucc = f i.succ)
    (i j : I n) : f i = f j := by
  have all (u : I n) : f 0 = f u := Fin.induction rfl (fun l e => e.trans (a l)) u
  exact (all i).symm.trans (all j)

theorem preserve (s : Narrow B h) (t : Narrow B k) (step : Step h k)
    (white : White B h) : White B k := by
  obtain ⟨i,row⟩ := (lines s.2 B).1
  obtain ⟨j,col⟩ := (lines t.2 B).2
  let p := (i,j)
  have m : Clear B h p := row j
  have d : Clear B k p := col i
  have old : h (B.east p) = some 0 := white i row j
  have live : k (B.south p) = some 1 := by
    rcases step _ _ (B.different p) (m _ (B.horizontal p)) (d _ (B.horizontal p))
      (m _ (B.vertical p)) (d _ (B.vertical p)) with e|e
    · exact (t.1.phase p d).mp (e.symm.trans old)
    exact e.symm.trans ((s.1.phase p m).mp old)
  intro a line b
  have down := sameLine (fun u => k (B.south (u,j)))
    (fun l => t.1.down l j (col _) (col _)) a i
  have across := sameLine (fun u => k (B.east (a,u)))
    (fun l => t.1.across a l (line _) (line _)) b j
  exact across.trans ((t.1.phase (a,j) (line j)).mpr (down.trans live))

theorem width (first : White B h) (endColor : k (B.east (0,0)) ≠ some 0)
    (full : ∀ v, k v ≠ none) (path : List (State V))
    (start : path.head? = some h) (finish : path.getLast? = some k)
    (moves : path.IsChain Step) (ok : ∀ y ∈ path, Sound B y) :
    ∃ y ∈ path, n + 1 ≤ (blanks y).card := by
  by_contra! no
  have narrow (y) (m : y ∈ path) : Narrow B y := ⟨ok y m,Nat.le_of_lt_succ (no y m)⟩
  have last : White B k := by
    clear ok no full endColor
    induction path generalizing h with
    | nil => contradiction
    | cons u l ih =>
      simp only [List.head?_cons,Option.some.injEq] at start
      subst u
      cases l with
      | nil => simp at finish; exact finish ▸ first
      | cons v tail =>
        have pair := List.isChain_cons_cons.mp moves
        exact ih (preserve (narrow _ (by simp)) (narrow v (by simp)) pair.1 first)
          rfl (by simpa using finish) pair.2 (fun y m => narrow _ (List.mem_cons_of_mem _ m))
  exact endColor (last 0 (fun _ v _ => full v) 0)

/-- What each clear cell reads. Its last two ports see fixed 0,1,
and its own outgoing rows each avoid 2,3. -/
def Bit (c : Option C) := c = some 0 ∨ c = some 1

structure Local (B : Board V n) (h : State V) (π : Cell n → C → C) : Prop where
  inj : ∀ p, Injective (π p)
  pins : ∀ p, Clear B h p → ∀ i : C, i = 2 ∨ i = 3 → π p i ≠ 0 ∧ π p i ≠ 1
  east : ∀ p, Clear B h p → Bit (h (B.east p)) ∧ h (B.east p) ≠ some (π p 0)
  south : ∀ p, Clear B h p → Bit (h (B.south p)) ∧ h (B.south p) ≠ some (π p 1)
  west : ∀ (i : I n) (j : Fin n), h (B.east (i,j.castSucc)) ≠ some (π (i,j.succ) 0)
  north : ∀ (i : Fin n) (j : I n), h (B.south (i.castSucc,j)) ≠ some (π (i.succ,j) 1)

omit [Fintype V] in
theorem binary (π : C → C) (inj : Injective π)
    (pins : ∀ i : C, i = 2 ∨ i = 3 → π i ≠ 0 ∧ π i ≠ 1) :
    (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  obtain ⟨a,e⟩ := Finite.surjective_of_injective inj 0
  obtain ⟨b,d⟩ := Finite.surjective_of_injective inj 1
  have mem : ∀ c : C, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
  rcases mem a with rfl|rfl|bad <;> rcases mem b with rfl|rfl|fail <;>
    first | exact Or.inl ⟨e,d⟩ | exact Or.inr ⟨d,e⟩ | exact ((pins _ bad).1 e).elim |
      exact ((pins _ fail).2 d).elim | exact (absurd (e.symm.trans d) (by decide))

omit [Fintype V] in
theorem sound {π} (a : Local B h π) : Sound B h := by
  have eq {u v : Option C} {c : C} (x : Bit u) (y : Bit v)
      (p : c = 0 ∨ c = 1) (n : u ≠ some c) (m : v ≠ some c) : u = v := by
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> rcases p with rfl|rfl <;>
      first | rfl | contradiction
  constructor
  · intro p m
    obtain ⟨x,y⟩ := a.east p m
    obtain ⟨t,z⟩ := a.south p m
    rcases binary _ (a.inj p) (a.pins p m) with ⟨e,d⟩|⟨e,d⟩ <;> rw [e] at y <;>
      rw [d] at z <;> unfold Bit at x t <;> grind
  · intro i j u v
    apply eq (a.east _ u).1 (a.east _ v).1 _ (a.west i j) (a.east _ v).2
    exact (binary _ (a.inj _) (a.pins _ v)).imp And.left And.left
  intro i j u v
  apply eq (a.south _ u).1 (a.south _ v).1 _ (a.north i j) (a.south _ v).2
  exact (binary _ (a.inj _) (a.pins _ v)).symm.imp And.right And.right

omit [Fintype V] in
/-- At a guard for color d the parent occupies port 0. If it
takes d, both entries at some other port must cease to show d. -/
theorem guard (d : C) (π : C → C) (inj : Injective π)
    (wrong : d ≠ π 0) (a : T → Bool → Option C)
    (fits : ∀ i b, a i b ≠ some (π (port i))) :
    ∃ i, ∀ b, a i b ≠ some d := by
  obtain ⟨c,e⟩ := Finite.surjective_of_injective inj d
  obtain ⟨i,rfl⟩ := portRange c (fun h => wrong (e.symm.trans (congrArg π h)))
  exact ⟨i,fun b => e ▸ fits i b⟩

/-- A private tree without blanks. U is its set of available rows.
Each of the three other colors has its own guard. -/
def Protected (old : V → C) (h : State V) : ℕ → Finset V → V → C → Prop
  | 0, U, v, a => v ∈ U ∧ old v = a ∧ h v ≠ none
  | k+1, U, v, a => v ∈ U ∧ old v = a ∧ h v ≠ none ∧
      ∀ d : C, d ≠ a → ∃ (π : C → C) (z : T → Bool → V),
        Injective π ∧ h v ≠ some (π 0) ∧ (∀ i b, h (z i b) ≠ some (π (port i))) ∧
        ∀ i, ∃ A : Bool → Finset V, Disjoint (A false) (A true) ∧
          ∀ b, A b ⊆ U.erase v ∧ Protected old h k (A b) (z i b) d

omit [Fintype V] in
theorem protectedCost {U D : Finset V} {k : ℕ} {v : V} {a : C} {old : V → C}
    (s : Protected old h k U v a) (moved : h v ≠ some a)
    (all : ∀ u ∈ U, u ∉ D → h u = some (old u)) : 2^(k+1) ≤ D.card + 1 := by
  induction k generalizing v U D a with
  | zero =>
      obtain ⟨m,was,_⟩ := s
      have vd : v ∈ D := Classical.byContradiction fun no =>
        moved ((all v m no).trans (congrArg some was))
      have := card_pos.mpr ⟨v,vd⟩
      omega
  | succ k ih =>
      obtain ⟨m,was,live,next⟩ := s
      have vd : v ∈ D := Classical.byContradiction
        (fun no => moved ((all v m no).trans (congrArg some was)))
      obtain ⟨d,e⟩ := Option.ne_none_iff_exists'.mp live
      obtain ⟨π,z,inj,wrong,fit,sub⟩ := next d (by rintro rfl; contradiction)
      obtain ⟨i,out⟩ := guard d π inj (by intro eq; apply wrong; rw [e,eq])
        (fun i b => h (z i b)) fit
      obtain ⟨A,dis,below⟩ := sub i
      have small (b) := ih (D := A b ∩ D) (below b).2 (out b)
        (fun w mw nw => all w (mem_erase.mp ((below b).1 mw)).2
          (fun md => nw (mem_inter.mpr ⟨mw,md⟩)))
      have inc (b) : A b ∩ D ⊆ D.erase v := fun w mw =>
        mem_erase.mpr ⟨(mem_erase.mp ((below b).1 (mem_inter.mp mw).1)).1,(mem_inter.mp mw).2⟩
      have le := card_le_card (union_subset (inc false) (inc true))
      rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),
        card_erase_of_mem vd] at le
      rw [pow_succ]
      have := small true
      have := small false
      omega

omit [Fintype V] in
/-- With both root rows forced to 1, the corner wire cannot stay 1. -/
theorem corner (π : C → C) (inj : Injective π) (left : π 0 ≠ 1) (right : π 1 ≠ 1)
    (last : π 3 ≠ 1) (wire : Option C) (fits : wire ≠ some (π 2)) :
    wire ≠ some 1 := by
  obtain ⟨c,e⟩ := Finite.surjective_of_injective inj 1
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
     (by decide : ∀ t : C, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) c
  rcases this with rfl|rfl|rfl|rfl
  · contradiction
  · contradiction
  · rwa [e] at fits
  contradiction

omit [Fintype V] in
/-- The top input of the corner and its outgoing south wire both
avoid the color on port 1. The top input also meets the root gate. -/
theorem forced {π} (a : Local B h π) (clear : Clear B h (0,0))
    (wire : Option C) (bit : Bit wire) (fits : wire ≠ some (π (0,0) 1))
    (gate : C → C) (inj : Injective gate) (left : gate 0 ≠ 1) (right : gate 1 ≠ 1)
    (last : gate 3 ≠ 1) (input : wire ≠ some (gate 2)) :
    h (B.east (0,0)) ≠ some 0 := by
  have old : wire = some 0 := bit.resolve_right (corner gate inj left right last wire input)
  obtain ⟨_,out⟩ := a.south _ clear
  have one : π (0,0) 1 = 1 :=
    ((binary _ (a.inj _) (a.pins _ clear)).imp And.right And.right).resolve_right
      (fun e => fits (old.trans (congrArg some e.symm)))
  intro eq
  exact out (((sound a).phase _ clear).mp eq |>.trans (congrArg some one.symm))

/-- A statewise bound suffices. The exceptional set may change at every step. -/
theorem barrier (old : V → C) (helpers : Finset V) (depth : ℕ)
    (first : White B h) (full : ∀ v, k v ≠ none) (path : List (State V))
    (start : path.head? = some h) (finish : path.getLast? = some k)
    (moves : path.IsChain Step)
    (trees : ∀ y ∈ path, ∀ v ∈ helpers, Clear B y (B.owner v) →
      ∃ U, Protected old y depth U v (old v))
    (pins : ∀ y ∈ path, (∀ v ∈ helpers, Clear B y (B.owner v) → y v = some (old v)) →
      (∃ π, Local B y π) ∧ ((∀ v, y v ≠ none) → y (B.east (0,0)) ≠ some 0)) :
    (∃ y ∈ path, n + 1 ≤ (blanks y).card) ∨
    ∃ y ∈ path, 2^(depth+1) ≤ #(univ.filter fun v => y v ≠ some (old v)) + 1 := by
  by_cases big : ∃ y ∈ path, 2^(depth+1) ≤ #(univ.filter fun v => y v ≠ some (old v)) + 1
  · exact .inr big
  have valid (y) (m : y ∈ path) := pins y m (by
    intro v mv clear
    obtain ⟨U,t⟩ := trees y m v mv clear
    by_contra wrong
    exact big ⟨y,m,protectedCost t wrong (fun w _ out =>
      Classical.byContradiction fun no => out (mem_filter.mpr ⟨mem_univ _,no⟩))⟩)
  have last : k ∈ path := by
    clear start moves trees pins big valid
    induction path with
    | nil => contradiction
    | cons a l ih =>
      cases l with
      | nil => simp at finish; simp [finish]
      | cons b t => exact List.mem_cons_of_mem _ (ih (by simpa using finish))
  refine .inl (width first ((valid k last).2 full) full path start finish moves ?_)
  intro y m
  obtain ⟨π,t⟩ := (valid y m).1
  exact sound t

end Reopen.Grid
