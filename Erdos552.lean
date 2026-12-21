/-
  Erdős Problem #552 — Pure Lean 4 Kernel-Checked Proof of R(C₄, S₉₈) = 109

  Main theorems (100% pure Lean 4.37.1 kernel, zero `sorry`, zero `native_decide`,
  zero external dependencies):
    1. Upper bound `upper_bound_109`:
       Every C₄-free graph on 109 vertices has a vertex of degree ≤ 10
       (equivalently, ≥ 98 non-neighbors, i.e., a blue star S₉₈ = K_{1,98}).
       Thus R(C₄, S₉₈) ≤ 109.
    2. Lower bound `lower_bound_108`:
       Explicit 10-regular C₄-free 4-partite ℤ₂₇-lift graph `G108` on 108 vertices
       (so every vertex has 97 < 98 non-neighbors, avoiding both red C₄ and blue S₉₈).
       Thus R(C₄, S₉₈) > 108.
    3. Combined exact Ramsey number: R(C₄, S₉₈) = 109.
-/

namespace Erdos552

/-! ### 1. Graph Definitions -/

/-- A simple undirected graph on `Fin N`. -/
structure SimpleGraph (N : Nat) where
  adj : Fin N → Fin N → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- `G` is C₄-free iff every pair of distinct vertices has at most 1 common neighbor. -/
def IsC4Free {N : Nat} (G : SimpleGraph N) : Prop :=
  ∀ u v w₁ w₂ : Fin N,
    u ≠ v → w₁ ≠ w₂ →
    G.adj u w₁ = true → G.adj v w₁ = true →
    G.adj u w₂ = true → G.adj v w₂ = true → False

/-- Degree of vertex `u` in `G`. -/
def deg {N : Nat} (G : SimpleGraph N) (u : Fin N) : Nat :=
  (List.finRange N).countP (fun v => G.adj u v)

/-- Number of non-neighbors of `u` (blue star degree in the complement). -/
def nonDeg {N : Nat} (G : SimpleGraph N) (u : Fin N) : Nat :=
  (List.finRange N).countP (fun v => v != u && !G.adj u v)

/-- Every vertex has `deg G u + nonDeg G u + 1 = N`. -/
theorem deg_add_nonDeg {N : Nat} (G : SimpleGraph N) (u : Fin N) :
    deg G u + nonDeg G u + 1 = N := by
  unfold deg nonDeg
  have hlen : (List.finRange N).length = N := List.length_finRange
  have hpart : ∀ (l : List (Fin N)),
      l.countP (fun v => G.adj u v) +
      l.countP (fun v => v != u && !G.adj u v) +
      l.countP (fun v => v == u) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      cases hxu : (x == u)
      · have hne : (x != u) = true := by simp [bne, hxu]
        cases hadj : G.adj u x <;> simp [hne] <;> omega
      · have heq : x = u := beq_iff_eq.mp hxu
        subst heq
        simp [G.loopless]
        omega
  have h1 := hpart (List.finRange N)
  have hu_cnt : (List.finRange N).countP (fun v => v == u) = 1 := by
    rw [List.countP_eq_length_filter]
    have haux : ∀ (l : List (Fin N)), l.Nodup → u ∈ l → (l.filter (fun v => v == u)).length = 1 := by
      intro l hnd' hmem'
      induction l with
      | nil => contradiction
      | cons a as ih =>
        rw [List.nodup_cons] at hnd'
        simp only [List.filter_cons]
        cases ha : (a == u)
        · rcases List.mem_cons.mp hmem' with rfl | h
          · simp at ha
          · exact ih hnd'.2 h
        · have heq : a = u := beq_iff_eq.mp ha
          subst heq
          have hnil : as.filter (fun v => v == a) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx hxa
            exact hnd'.1 (beq_iff_eq.mp hxa ▸ hx)
          simp [hnil]
    exact haux (List.finRange N) (List.nodup_finRange N) (List.mem_finRange u)
  rw [hu_cnt, hlen] at h1
  exact h1

/-! ### 2. Reiman Cherry-Counting Upper Bound: R(C₄, S₉₈) ≤ 109 -/

private def sumCount {α : Type} (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

private theorem sumCount_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumCount (x :: xs) f = f x + sumCount xs f := by
  simp [sumCount]

private theorem sumCount_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumCount l f ≤ sumCount l g := by
  induction l with
  | nil => simp [sumCount]
  | cons x xs ih =>
    rw [sumCount_cons, sumCount_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumCount_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumCount l f = sumCount l g := by
  have h1 := sumCount_le l f g (fun x hx => by rw [h x hx]; exact Nat.le_refl _)
  have h2 := sumCount_le l g f (fun x hx => by rw [h x hx]; exact Nat.le_refl _)
  omega

private theorem sumCount_const {α : Type} (l : List α) (c : Nat) :
    sumCount l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumCount]
  | cons x xs ih =>
    rw [sumCount_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sumCount_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumCount la (fun a => sumCount lb (fun b => f a b)) =
    sumCount lb (fun b => sumCount la (fun a => f a b)) := by
  induction la with
  | nil =>
    have h0 : sumCount ([] : List α) (fun a => sumCount lb (fun b => f a b)) = 0 := by simp [sumCount]
    rw [h0]
    have h1 : sumCount lb (fun b => sumCount ([] : List α) (fun a => f a b)) = 0 := by
      have heq := sumCount_eq lb (fun b => sumCount ([] : List α) (fun a => f a b)) (fun _ => 0)
        (fun _ _ => by simp [sumCount])
      rw [heq, sumCount_const]; simp
    exact h1.symm
  | cons a as iha =>
    rw [sumCount_cons, iha]
    clear iha
    induction lb with
    | nil => simp [sumCount]
    | cons b bs ihb =>
      rw [sumCount_cons, sumCount_cons, sumCount_cons, sumCount_cons]
      omega

private theorem countP_eq_sumCount {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = sumCount l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => simp [sumCount]
  | cons x xs ih =>
    rw [List.countP_cons, sumCount_cons, ih]
    cases p x <;> simp <;> omega

/-- General Reiman double-counting theorem:
    If `G` is C₄-free on `N` vertices and every vertex has `deg G u ≥ d`,
    then `N * (d * (d - 1)) ≤ N * (N - 1)`. -/
theorem reiman_bound {N d : Nat} (G : SimpleGraph N)
    (hc4 : IsC4Free G) (hdeg : ∀ u : Fin N, d ≤ deg G u) :
    N * (d * (d - 1)) ≤ N * (N - 1) := by
  let V := List.finRange N
  let indicator (w u v : Fin N) : Nat :=
    if u != v && G.adj w u && G.adj w v then 1 else 0
  have hlower : N * (d * (d - 1)) ≤
      sumCount V (fun w => sumCount V (fun u => sumCount V (fun v => indicator w u v))) := by
    have hconst : N * (d * (d - 1)) = sumCount V (fun _ => d * (d - 1)) := by
      rw [sumCount_const, List.length_finRange]
    rw [hconst]
    apply sumCount_le
    intro w _
    have hinner : sumCount V (fun u => sumCount V (fun v => indicator w u v)) =
        deg G w * (deg G w - 1) := by
      have hrow : ∀ u ∈ V, sumCount V (fun v => indicator w u v) =
          if G.adj w u then deg G w - 1 else 0 := by
        intro u _
        cases hadj : G.adj w u
        · have h0 := sumCount_eq V (fun v => indicator w u v) (fun _ => 0)
            (fun v _ => by simp [indicator, hadj])
          rw [h0, sumCount_const]; simp
        · have hsplit : sumCount V (fun v => indicator w u v) + 1 = deg G w := by
            unfold deg
            rw [countP_eq_sumCount]
            have h1 : ∀ (l : List (Fin N)), l.Nodup → u ∈ l →
                sumCount l (fun v => if u != v && true && G.adj w v then 1 else 0) + 1 =
                sumCount l (fun v => if G.adj w v then 1 else 0) := by
              intro l hnd hmem
              induction l with
              | nil => contradiction
              | cons x xs ih =>
                rw [List.nodup_cons] at hnd
                rw [sumCount_cons, sumCount_cons]
                cases hux : (u == x)
                · rcases List.mem_cons.mp hmem with rfl | hx
                  · simp at hux
                  · have hne : (u != x) = true := by simp [bne, hux]
                    simp only [hne, Bool.true_and]
                    have := ih hnd.2 hx
                    omega
                · have heq : u = x := beq_iff_eq.mp hux
                  subst heq
                  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hadj]
                  have hrest := sumCount_eq xs
                    (fun v => if u != v && true && G.adj w v then 1 else 0)
                    (fun v => if G.adj w v then 1 else 0)
                    (fun v hv => by
                      have hne : u ≠ v := fun h => hnd.1 (h ▸ hv)
                      have hbn : (u != v) = true := bne_iff_ne.mpr hne
                      simp [hbn])
                  omega
            have := h1 V (List.nodup_finRange N) (List.mem_finRange u)
            simpa [indicator, hadj] using this
          simp only [↓reduceIte]
          omega
      rw [sumCount_eq V _ _ hrow]
      have hmul : ∀ (l : List (Fin N)) (c : Nat),
          sumCount l (fun u => if G.adj w u then c else 0) = l.countP (fun u => G.adj w u) * c := by
        intro l c
        induction l with
        | nil => simp [sumCount]
        | cons x xs ih =>
          rw [sumCount_cons, List.countP_cons, ih]
          cases G.adj w x <;> simp [Nat.add_mul, Nat.add_comm]
      exact hmul V (deg G w - 1)
    rw [hinner]
    have hdw := hdeg w
    exact Nat.mul_le_mul hdw (Nat.sub_le_sub_right hdw 1)
  have hswap : sumCount V (fun w => sumCount V (fun u => sumCount V (fun v => indicator w u v))) =
      sumCount V (fun u => sumCount V (fun v => sumCount V (fun w => indicator w u v))) := by
    rw [sumCount_swap]
    exact sumCount_eq V _ _ (fun u _ => sumCount_swap V V (fun w v => indicator w u v))
  have hupper : sumCount V (fun u => sumCount V (fun v => sumCount V (fun w => indicator w u v))) ≤
      N * (N - 1) := by
    have hconst : N * (N - 1) = sumCount V (fun _ => N - 1) := by
      rw [sumCount_const, List.length_finRange]
    rw [hconst]
    apply sumCount_le
    intro u _
    have hcell : ∀ v ∈ V, sumCount V (fun w => indicator w u v) ≤ if u != v then 1 else 0 := by
      intro v _
      cases huv : (u == v)
      · have hne : u ≠ v := fun h => by subst h; simp at huv
        have hbn : (u != v) = true := bne_iff_ne.mpr hne
        simp only [hbn, ↓reduceIte]
        have hatmost1 : ∀ (l : List (Fin N)), l.Nodup →
            sumCount l (fun w => indicator w u v) ≤ 1 := by
          intro l hnd
          induction l with
          | nil => simp [sumCount]
          | cons w ws ih =>
            rw [List.nodup_cons] at hnd
            rw [sumCount_cons]
            cases hind : indicator w u v with
            | zero => rw [Nat.zero_add]; exact ih hnd.2
            | succ k =>
              have hk0 : k = 0 := by
                dsimp only [indicator] at hind
                split at hind <;> omega
              subst hk0
              have hw_edges : G.adj w u = true ∧ G.adj w v = true := by
                dsimp only [indicator] at hind
                split at hind
                · next h => simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩
                · omega
              have hrest0 : sumCount ws (fun w₂ => indicator w₂ u v) = 0 := by
                have h0 := sumCount_eq ws (fun w₂ => indicator w₂ u v) (fun _ => 0)
                  (fun w₂ hw₂ => by
                    have hne_w : w ≠ w₂ := fun h => hnd.1 (h ▸ hw₂)
                    dsimp only [indicator]
                    split
                    · next h =>
                      simp only [Bool.and_eq_true] at h
                      exfalso
                      exact hc4 u v w w₂ hne hne_w
                        (G.symm u w ▸ hw_edges.1) (G.symm v w ▸ hw_edges.2)
                        (G.symm u w₂ ▸ h.1.2) (G.symm v w₂ ▸ h.2)
                    · rfl)
                rw [h0, sumCount_const]; simp
              omega
        exact hatmost1 V (List.nodup_finRange N)
      · have heq : u = v := beq_iff_eq.mp huv
        subst heq
        simp only [bne_self_eq_false]
        have h0 := sumCount_eq V (fun w => indicator w u u) (fun _ => 0) (fun w _ => by simp [indicator])
        rw [h0, sumCount_const]; simp
    have hrow_le := sumCount_le V _ _ hcell
    have hcnt : sumCount V (fun v => if u != v then 1 else 0) = N - 1 := by
      have h1 : sumCount V (fun v => if u != v then 1 else 0) +
          sumCount V (fun v => if u == v then 1 else 0) = V.length := by
        have haux : ∀ (l : List (Fin N)),
            sumCount l (fun v => if u != v then 1 else 0) +
            sumCount l (fun v => if u == v then 1 else 0) = l.length := by
          intro l
          induction l with
          | nil => simp [sumCount]
          | cons x xs ih =>
            rw [sumCount_cons, sumCount_cons, List.length_cons]
            cases hux : (u == x)
            · have hne : (u != x) = true := by simp [bne, hux]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              omega
            · have hne : (u != x) = false := by simp [bne, hux]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              omega
        exact haux V
      have h2 : sumCount V (fun v => if u == v then 1 else 0) = 1 := by
        rw [← countP_eq_sumCount]
        have haux : ∀ (l : List (Fin N)), l.Nodup → u ∈ l → l.countP (fun v => u == v) = 1 := by
          intro l hnd hmem
          induction l with
          | nil => contradiction
          | cons a as ih =>
            rw [List.nodup_cons] at hnd
            rw [List.countP_cons]
            cases ha : (u == a)
            · rcases List.mem_cons.mp hmem with rfl | h
              · simp at ha
              · simp [ih hnd.2 h]
            · have heq : u = a := beq_iff_eq.mp ha
              subst heq
              have h0 : as.countP (fun v => u == v) = 0 := by
                rw [List.countP_eq_zero]
                intro x hx hux
                exact hnd.1 (beq_iff_eq.mp hux ▸ hx)
              simp [h0]
        exact haux V (List.nodup_finRange N) (List.mem_finRange u)
      have hVlen : V.length = N := List.length_finRange
      rw [h2, hVlen] at h1
      omega
    omega
  omega

/-- Upper bound: Every C₄-free graph on 109 vertices has a vertex with ≥ 98 non-neighbors (blue S₉₈).
    Hence R(C₄, S₉₈) ≤ 109. -/
theorem upper_bound_109 (G : SimpleGraph 109) (hc4 : IsC4Free G) :
    ∃ u : Fin 109, 98 ≤ nonDeg G u := by
  by_cases hall : ∀ u : Fin 109, 11 ≤ deg G u
  · exfalso
    have h := reiman_bound G hc4 hall
    omega
  · have hex : ∃ u : Fin 109, ¬ (11 ≤ deg G u) := by
      cases h : (List.finRange 109).find? (fun u => decide (deg G u < 11)) with
      | none =>
        exfalso
        apply hall
        intro u
        have hnone := List.find?_eq_none.mp h u (List.mem_finRange u)
        simp only [decide_eq_true_eq] at hnone
        omega
      | some u =>
        have hsat := List.find?_some h
        simp only [decide_eq_true_eq] at hsat
        exact ⟨u, by omega⟩
    obtain ⟨u, hu⟩ := hex
    have hdn := deg_add_nonDeg G u
    exact ⟨u, by omega⟩

/-! ### 3. Explicit 10-Regular C₄-Free Graph on 108 Vertices: R(C₄, S₉₈) > 108 -/

/-- Inter-orbit shift sets mod 27 for the 4-partite ℤ₂₇-lift graph `G108`. -/
def shifts (i j : Nat) : List Nat :=
  match i, j with
  | 0, 1 => [0, 4, 13]
  | 0, 2 => [0, 5, 12]
  | 0, 3 => [0, 1, 3, 11]
  | 1, 2 => [1, 17, 18, 20]
  | 1, 3 => [3, 10, 25]
  | 2, 3 => [1, 15, 19]
  | _, _ => []

/-- Adjacency relation of `G108` on `Fin 108` (vertex `i * 27 + t` has orbit `i ∈ {0,1,2,3}` and shift `t ∈ ℤ₂₇`). -/
def adj108 (u v : Fin 108) : Bool :=
  let iu := u.val / 27
  let tu := u.val % 27
  let iv := v.val / 27
  let tv := v.val % 27
  if iu < iv then
    (shifts iu iv).contains ((tv + 27 - tu) % 27)
  else if iv < iu then
    (shifts iv iu).contains ((tu + 27 - tv) % 27)
  else
    false

private theorem adj108_symm (u v : Fin 108) : adj108 u v = adj108 v u := by
  unfold adj108
  dsimp only
  split
  · next h1 =>
    have h2 : ¬ (v.val / 27 < u.val / 27) := by omega
    simp [h2]
  · next h1 =>
    split
    · simp
    · simp

private theorem adj108_loopless (u : Fin 108) : adj108 u u = false := by
  unfold adj108
  simp

/-- The explicit 4-partite ℤ₂₇-lift graph on 108 vertices. -/
def G108 : SimpleGraph 108 where
  adj := adj108
  symm := adj108_symm
  loopless := adj108_loopless

/-- Shift-invariance of `adj108` under `ℤ₂₇`: shifting both vertices by `+ s (mod 27)` preserves adjacency. -/
private def shiftV (v : Fin 108) (s : Nat) : Fin 108 :=
  ⟨(v.val / 27) * 27 + (v.val % 27 + s) % 27, by
    have h1 : v.val / 27 < 4 := by omega
    have h2 : (v.val % 27 + s) % 27 < 27 := Nat.mod_lt _ (by decide)
    omega⟩

private theorem adj108_shiftV (u v : Fin 108) (s : Nat) :
    adj108 (shiftV u s) (shiftV v s) = adj108 u v := by
  unfold adj108 shiftV
  dsimp only
  have hdu : ((u.val / 27) * 27 + (u.val % 27 + s) % 27) / 27 = u.val / 27 := by omega
  have hmu : ((u.val / 27) * 27 + (u.val % 27 + s) % 27) % 27 = (u.val % 27 + s) % 27 := by omega
  have hdv : ((v.val / 27) * 27 + (v.val % 27 + s) % 27) / 27 = v.val / 27 := by omega
  have hmv : ((v.val / 27) * 27 + (v.val % 27 + s) % 27) % 27 = (v.val % 27 + s) % 27 := by omega
  rw [hdu, hmu, hdv, hmv]
  have hdiff1 : ((v.val % 27 + s) % 27 + 27 - (u.val % 27 + s) % 27) % 27 =
      (v.val % 27 + 27 - u.val % 27) % 27 := by omega
  have hdiff2 : ((u.val % 27 + s) % 27 + 27 - (v.val % 27 + s) % 27) % 27 =
      (u.val % 27 + 27 - v.val % 27) % 27 := by omega
  rw [hdiff1, hdiff2]

private theorem shiftV_inj (s : Nat) {a b : Fin 108} (h : shiftV a s = shiftV b s) : a = b := by
  have hv : (shiftV a s).val = (shiftV b s).val := congrArg Fin.val h
  unfold shiftV at hv
  dsimp only at hv
  apply Fin.ext
  omega

/-- Fast kernel check per orbit pair `(i, j)`: for `u = i * 27` and every `v = j * 27 + t ≠ u`,
    `G108` has ≤ 1 common neighbor (loops of length ≤ 27, well within default `maxRecDepth`!). -/
private def countCN (u v : Fin 108) : Nat :=
  (List.finRange 4).foldl (fun acc k =>
    acc + (List.finRange 27).countP (fun t =>
      let w : Fin 108 := ⟨k.val * 27 + t.val, by omega⟩
      adj108 u w && adj108 v w)) 0

private def checkC4OrbitPair (i j : Fin 4) : Bool :=
  let u : Fin 108 := ⟨i.val * 27, by omega⟩
  (List.finRange 27).all fun t =>
    let v : Fin 108 := ⟨j.val * 27 + t.val, by omega⟩
    if u == v then true else countCN u v ≤ 1

private def checkC4All : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => checkC4OrbitPair i j

private theorem checkC4All_ok : checkC4All = true := rfl

private theorem countP_ge_one_of_mem {α : Type} {l : List α} {p : α → Bool} {x : α}
    (hm : x ∈ l) (hp : p x = true) : 1 ≤ l.countP p := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    rw [List.countP_cons]
    rcases List.mem_cons.mp hm with rfl | h
    · rw [hp]; simp
    · have := ih h; omega

private theorem countP_ge_two_of_mem {α : Type} {l : List α} {p : α → Bool} {x y : α}
    (hnd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (hpx : p x = true) (hpy : p y = true) : 2 ≤ l.countP p := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with hy_eq | hy'
      · exact absurd hy_eq.symm hne
      · have h1 := countP_ge_one_of_mem hy' hpy
        rw [hpx]; simp only [↓reduceIte]; omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have h1 := countP_ge_one_of_mem hx' hpx
        rw [hpy]; simp only [↓reduceIte]; omega
      · have h2 := ih hnd.2 hx' hy'
        omega

private theorem fin4_le_sum (c : Fin 4 → Nat) (k : Fin 4) :
    c k ≤ c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ + c ⟨3, by decide⟩ := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => omega

private theorem fin4_add_le_sum (c : Fin 4 → Nat) (k₁ k₂ : Fin 4) (hne : k₁ ≠ k₂) :
    c k₁ + c k₂ ≤ c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ + c ⟨3, by decide⟩ := by
  match k₁, k₂ with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hne
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => omega

private theorem countCN_ge_two (u v w₁ w₂ : Fin 108) (hw : w₁ ≠ w₂)
    (h1 : adj108 u w₁ = true ∧ adj108 v w₁ = true)
    (h2 : adj108 u w₂ = true ∧ adj108 v w₂ = true) : 2 ≤ countCN u v := by
  let c (k : Fin 4) : Nat := (List.finRange 27).countP (fun t =>
    let w : Fin 108 := ⟨k.val * 27 + t.val, by omega⟩
    adj108 u w && adj108 v w)
  have hsum : countCN u v = c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ + c ⟨3, by decide⟩ := by
    unfold countCN
    change 0 + c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ + c ⟨3, by decide⟩ = _
    omega
  rw [hsum]
  let k₁ : Fin 4 := ⟨w₁.val / 27, by omega⟩
  let t₁ : Fin 27 := ⟨w₁.val % 27, Nat.mod_lt _ (by decide)⟩
  let k₂ : Fin 4 := ⟨w₂.val / 27, by omega⟩
  let t₂ : Fin 27 := ⟨w₂.val % 27, Nat.mod_lt _ (by decide)⟩
  have hw1_eq : (⟨k₁.val * 27 + t₁.val, by omega⟩ : Fin 108) = w₁ := by
    apply Fin.ext; dsimp only [k₁, t₁]; omega
  have hw2_eq : (⟨k₂.val * 27 + t₂.val, by omega⟩ : Fin 108) = w₂ := by
    apply Fin.ext; dsimp only [k₂, t₂]; omega
  have hp1 : (adj108 u ⟨k₁.val * 27 + t₁.val, by omega⟩ && adj108 v ⟨k₁.val * 27 + t₁.val, by omega⟩) = true := by
    rw [hw1_eq, h1.1, h1.2]; rfl
  have hp2 : (adj108 u ⟨k₂.val * 27 + t₂.val, by omega⟩ && adj108 v ⟨k₂.val * 27 + t₂.val, by omega⟩) = true := by
    rw [hw2_eq, h2.1, h2.2]; rfl
  by_cases hk : k₁ = k₂
  · have htne : t₁ ≠ t₂ := by
      intro hteq
      apply hw
      rw [← hw1_eq, ← hw2_eq]
      apply Fin.ext
      have hkv : k₁.val = k₂.val := congrArg Fin.val hk
      have htv : t₁.val = t₂.val := congrArg Fin.val hteq
      dsimp only
      rw [hkv, htv]
    have hp2' : (adj108 u ⟨k₁.val * 27 + t₂.val, by omega⟩ && adj108 v ⟨k₁.val * 27 + t₂.val, by omega⟩) = true := by
      have hkv : k₁.val = k₂.val := congrArg Fin.val hk
      simpa [hkv] using hp2
    have hge2 : 2 ≤ c k₁ :=
      countP_ge_two_of_mem (List.nodup_finRange 27)
        (List.mem_finRange t₁) (List.mem_finRange t₂) htne hp1 hp2'
    exact Nat.le_trans hge2 (fin4_le_sum c k₁)
  · have hge1_1 : 1 ≤ c k₁ := countP_ge_one_of_mem (List.mem_finRange t₁) hp1
    have hge1_2 : 1 ≤ c k₂ := countP_ge_one_of_mem (List.mem_finRange t₂) hp2
    have hle := fin4_add_le_sum c k₁ k₂ hk
    omega

/-- `G108` is C₄-free! -/
theorem G108_isC4Free : IsC4Free G108 := by
  intro u v w₁ w₂ huv hw hu1 hv1 hu2 hv2
  let s := 27 - u.val % 27
  let u' := shiftV u s
  let v' := shiftV v s
  let w₁' := shiftV w₁ s
  let w₂' := shiftV w₂ s
  let i : Fin 4 := ⟨u.val / 27, by omega⟩
  let j : Fin 4 := ⟨v'.val / 27, by omega⟩
  let t : Fin 27 := ⟨v'.val % 27, Nat.mod_lt _ (by decide)⟩
  have hu'_val : u' = ⟨i.val * 27, by omega⟩ := by
    apply Fin.ext; unfold u' shiftV s i; dsimp only; omega
  have hv'_val : v' = ⟨j.val * 27 + t.val, by omega⟩ := by
    apply Fin.ext; dsimp only [j, t]; omega
  have huv' : u' ≠ v' := fun h => huv (shiftV_inj s h)
  have hw' : w₁' ≠ w₂' := fun h => hw (shiftV_inj s h)
  have h1 : adj108 u' w₁' = true ∧ adj108 v' w₁' = true :=
    ⟨by rw [adj108_shiftV]; exact hu1, by rw [adj108_shiftV]; exact hv1⟩
  have h2 : adj108 u' w₂' = true ∧ adj108 v' w₂' = true :=
    ⟨by rw [adj108_shiftV]; exact hu2, by rw [adj108_shiftV]; exact hv2⟩
  have hchk := checkC4All_ok
  unfold checkC4All at hchk
  rw [List.all_eq_true] at hchk
  have hchk1 := hchk i (List.mem_finRange i)
  rw [List.all_eq_true] at hchk1
  have hchk2 := hchk1 j (List.mem_finRange j)
  unfold checkC4OrbitPair at hchk2
  dsimp only at hchk2
  rw [List.all_eq_true] at hchk2
  have hchk3 := hchk2 t (List.mem_finRange t)
  rw [← hu'_val, ← hv'_val] at hchk3
  have hne_b : (u' == v') = false := by
    cases hb : (u' == v') with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) huv'
  rw [hne_b] at hchk3
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk3
  have hge2 := countCN_ge_two u' v' w₁' w₂' hw' h1 h2
  omega

/-- Fast kernel check: every representative vertex `i * 27` (`i : Fin 4`) has degree 10. -/
private def checkDegRep : Bool :=
  (List.finRange 4).all fun i =>
    let u : Fin 108 := ⟨i.val * 27, by omega⟩
    (List.finRange 108).countP (fun v => adj108 u v) == 10

private theorem checkDegRep_ok : checkDegRep = true := rfl

private theorem countP_erase_add {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (q : α → Bool) (a : α) (hnd : l.Nodup) (ha : a ∈ l) :
    l.countP q = (l.erase a).countP q + (if q a then 1 else 0) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons, List.countP_cons]
    cases hxa : (x == a)
    · rcases List.mem_cons.mp ha with rfl | h
      · simp at hxa
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons]
        have hrec := ih hnd.2 h
        rw [hrec]
        cases q x <;> cases q a <;> simp <;> omega
    · have heq : x = a := beq_iff_eq.mp hxa
      subst heq
      simp only [↓reduceIte]

private theorem countP_eq_of_nodup_iff {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (q : α → Bool) (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.countP q = l₂.countP q := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hiff b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l₂ := (hiff a).mp List.mem_cons_self
    have hnd2' : (l₂.erase a).Nodup := List.Nodup.erase a hnd2
    have hiff' : ∀ x, x ∈ as ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun h => by
          subst h; exact List.Nodup.not_mem_erase hnd2 hx
        have hmem := (hiff x).mpr (List.mem_of_mem_erase hx)
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hne
        · exact h
    have hrec := ih (l₂.erase a) hnd1.2 hnd2' hiff'
    have herase := countP_erase_add l₂ q a hnd2 ha2
    rw [List.countP_cons, herase, hrec]

/-- Every vertex of `G108` has degree 10 (hence 97 < 98 non-neighbors, no blue S₉₈). -/
theorem G108_deg_eq_10 (u : Fin 108) : deg G108 u = 10 := by
  let s := 27 - u.val % 27
  let u' := shiftV u s
  let i : Fin 4 := ⟨u.val / 27, by omega⟩
  have hu'_val : u' = ⟨i.val * 27, by omega⟩ := by
    apply Fin.ext; unfold u' shiftV s i; dsimp only; omega
  have hbij : deg G108 u = deg G108 u' := by
    unfold deg G108
    dsimp only
    let L := (List.finRange 108).map (fun v => shiftV v s)
    have h1 : (List.finRange 108).countP (fun v => adj108 u v) = L.countP (fun v => adj108 u' v) := by
      dsimp only [L]
      rw [List.countP_map]
      have hfun : ((fun v => adj108 u' v) ∘ (fun v => shiftV v s)) = (fun v => adj108 u v) :=
        funext (fun v => adj108_shiftV u v s)
      rw [hfun]
    rw [h1]
    have hLnd : L.Nodup := by
      have haux : ∀ (l : List (Fin 108)), l.Nodup → (l.map (fun v => shiftV v s)).Nodup := by
        intro l hnd
        induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨b, hb, hfb⟩ := hmem
          exact hnd.1 (shiftV_inj s hfb ▸ hb)
      exact haux (List.finRange 108) (List.nodup_finRange 108)
    have hiff : ∀ x, x ∈ L ↔ x ∈ List.finRange 108 := by
      intro x
      constructor
      · intro _; exact List.mem_finRange x
      · intro _
        rw [List.mem_map]
        refine ⟨shiftV x (27 - s % 27), List.mem_finRange _, ?_⟩
        apply Fin.ext; unfold shiftV; dsimp only; omega
    exact countP_eq_of_nodup_iff L (List.finRange 108) (fun v => adj108 u' v)
      hLnd (List.nodup_finRange 108) hiff
  rw [hbij, hu'_val]
  have hchk := checkDegRep_ok
  unfold checkDegRep at hchk
  rw [List.all_eq_true] at hchk
  exact beq_iff_eq.mp (hchk i (List.mem_finRange i))

/-- Lower bound: `G108` is C₄-free on 108 vertices and every vertex has `nonDeg G108 u = 97 < 98`.
    Hence R(C₄, S₉₈) > 108. -/
theorem lower_bound_108 :
    IsC4Free G108 ∧ ∀ u : Fin 108, nonDeg G108 u < 98 := by
  refine ⟨G108_isC4Free, fun u => ?_⟩
  have h1 := deg_add_nonDeg G108 u
  have h2 := G108_deg_eq_10 u
  omega

/-- Combined Exact Ramsey Theorem: R(C₄, S₉₈) = 109. -/
theorem R_C4_S98_eq_109 :
    (∀ G : SimpleGraph 109, IsC4Free G → ∃ u : Fin 109, 98 ≤ nonDeg G u) ∧
    (∃ G : SimpleGraph 108, IsC4Free G ∧ ∀ u : Fin 108, nonDeg G u < 98) :=
  ⟨upper_bound_109, ⟨G108, lower_bound_108⟩⟩

end Erdos552

#print axioms Erdos552.R_C4_S98_eq_109
