import Target

open scoped BigOperators

-- The quadratic form of a permutation update is the negative of half its squared difference.
private theorem permutation_energy {A : Type*} [Fintype A]
    (σ : Equiv.Perm A) (f : A → ℝ) :
    (∑ x, f x * (f (σ x) - f x)) = -(1 / 2 : ℝ) * ∑ x, (f (σ x) - f x)^2 := by
  have hperm : (∑ x, (f (σ x))^2) = ∑ x, (f x)^2 :=
    Equiv.sum_comp σ (fun x => (f x)^2)
  have heq : (∑ x, (f (σ x) - f x)^2) =
      ∑ x, ((f (σ x))^2 + (f x)^2 - 2 * (f x * f (σ x))) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hperm]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← pow_two]
  ring

theorem permutation_markov_kernel {A I : Type*} [Fintype A] [Fintype I]
    (σ : I → Equiv.Perm A) (f : A → ℝ) :
    (∀ y, (∑ i, (f (σ i y) - f y)) = 0) ↔
      ∀ i y, f (σ i y) = f y := by
  constructor
  · intro hf
    have heq : (∑ y, f y * ∑ i, (f (σ i y) - f y)) = 0 := by
      simp [hf]
    simp_rw [Finset.mul_sum] at heq
    rw [Finset.sum_comm] at heq
    simp_rw [permutation_energy] at heq
    rw [← Finset.mul_sum] at heq
    have hzero : (∑ i, ∑ y, (f (σ i y) - f y)^2) = 0 := by linarith
    have hi (i : I) : (∑ y, (f (σ i y) - f y)^2) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun y _ => sq_nonneg _)).1 hzero i (Finset.mem_univ _)
    intro i y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => sq_nonneg (f (σ i y) - f y))).1 (hi i) y (Finset.mem_univ _)
    nlinarith
  · intro h y
    simp [h]

-- Functions in the generator kernel descend to the quotient by bond moves.
def moveRelation {A I : Type*} (σ : I → Equiv.Perm A) (x y : A) : Prop :=
  ∃ i, σ i x = y

def invariantFunctions {A I : Type*} (σ : I → Equiv.Perm A) :
    Submodule ℝ (A → ℝ) where
  carrier := { f | ∀ i y, f (σ i y) = f y }
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change ∀ i y, f (σ i y) + g (σ i y) = f y + g y
    intro i y
    rw [hf i y, hg i y]
  smul_mem' := by
    intro t f hf
    change ∀ i y, t * f (σ i y) = t * f y
    intro i y
    rw [hf i y]

def invariantFunctionsEquiv {A I : Type*} (σ : I → Equiv.Perm A) :
    invariantFunctions σ ≃ₗ[ℝ] (Quot (moveRelation σ) → ℝ) where
  toFun f := Quot.lift f.val (by
    intro x y h
    obtain ⟨i, rfl⟩ := h
    exact (f.property i x).symm)
  invFun h := ⟨fun x => h (Quot.mk _ x), by
    intro i y
    exact congrArg h (Quot.sound (show moveRelation σ y (σ i y) from ⟨i, rfl⟩)).symm⟩
  left_inv := by
    intro f
    apply Subtype.ext
    rfl
  right_inv := by
    intro h
    funext x
    induction x using Quot.inductionOn
    rfl
  map_add' := by
    intro f g
    funext x
    induction x using Quot.inductionOn
    rfl
  map_smul' := by
    intro t f
    funext x
    induction x using Quot.inductionOn
    rfl

theorem finrank_invariantFunctions {A I : Type*} [Fintype A] (σ : I → Equiv.Perm A) :
    Module.finrank ℝ (invariantFunctions σ) = Nat.card (Quot (moveRelation σ)) := by
  classical
  letI : Finite (Quot (moveRelation σ)) :=
    Finite.of_surjective (Quot.mk (moveRelation σ)) (fun q => by
      induction q using Quot.inductionOn with
      | _ x => exact ⟨x, rfl⟩)
  letI := Fintype.ofFinite (Quot (moveRelation σ))
  rw [(invariantFunctionsEquiv σ).finrank_eq, Nat.card_eq_fintype_card,
    Module.finrank_fintype_fun_eq_card]

private theorem generator_apply {L : ℕ}
    (rule : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (σ : Fin L → Equiv.Perm (Eq612Markov.Configuration L))
    (hσ : ∀ i x, Eq612Markov.move rule i x = σ i x)
    (f : Eq612Markov.Configuration L → ℝ) (y : Eq612Markov.Configuration L) :
    Matrix.mulVec (Eq612Markov.generator rule) f y = ∑ i, (f ((σ i).symm y) - f y) := by
  classical
  unfold Matrix.mulVec dotProduct Eq612Markov.generator
  simp_rw [hσ, Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib]
  have heq (x : Eq612Markov.Configuration L) : σ i x = y ↔ x = (σ i).symm y :=
    (Equiv.eq_symm_apply (σ i)).symm
  simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem generator_kernel_eq_invariants {L : ℕ}
    (rule : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (σ : Fin L → Equiv.Perm (Eq612Markov.Configuration L))
    (hσ : ∀ i x, Eq612Markov.move rule i x = σ i x) :
    LinearMap.ker (Eq612Markov.generator rule).mulVecLin = invariantFunctions σ := by
  ext f
  change Matrix.mulVec (Eq612Markov.generator rule) f = 0 ↔ ∀ i y, f (σ i y) = f y
  constructor
  · intro hf
    have hpoint (y : Eq612Markov.Configuration L) :
        (∑ i, (f ((σ i).symm y) - f y)) = 0 := by
      rw [← generator_apply rule σ hσ, hf]
      rfl
    have hfixed := (permutation_markov_kernel (fun i => (σ i).symm) f).mp hpoint
    intro i y
    simpa using (hfixed i (σ i y)).symm
  · intro hf
    funext y
    rw [generator_apply rule σ hσ]
    have hfixed (i : Fin L) : f ((σ i).symm y) = f y := by
      simpa using (hf i ((σ i).symm y)).symm
    simp [hfixed]

theorem generator_kernel_finrank {L : ℕ}
    (rule : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (σ : Fin L → Equiv.Perm (Eq612Markov.Configuration L))
    (hσ : ∀ i x, Eq612Markov.move rule i x = σ i x) :
    Module.finrank ℝ (LinearMap.ker (Eq612Markov.generator rule).mulVecLin) =
      Nat.card (Quot (moveRelation σ)) := by
  rw [generator_kernel_eq_invariants rule σ hσ, finrank_invariantFunctions]

private theorem nextSite_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    Eq612Markov.nextSite i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (i.val + 1) % L = i.val at he
  have hi := i.isLt
  by_cases ht : i.val + 1 = L
  · rw [ht, Nat.mod_self] at he
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L)] at he
    omega

private theorem move_left {L : ℕ} (hL : 2 ≤ L)
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3) (i : Fin L)
    (x : Eq612Markov.Configuration L) :
    Eq612Markov.move r i x i = (r i (x i) (x (Eq612Markov.nextSite i))).1 := by
  simp [Eq612Markov.move, Function.update_of_ne (Ne.symm (nextSite_ne hL i))]

private theorem move_right {L : ℕ}
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3) (i : Fin L)
    (x : Eq612Markov.Configuration L) :
    Eq612Markov.move r i x (Eq612Markov.nextSite i) =
      (r i (x i) (x (Eq612Markov.nextSite i))).2 := by
  simp [Eq612Markov.move]

private theorem move_other {L : ℕ}
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3) (i k : Fin L)
    (x : Eq612Markov.Configuration L) (hi : k ≠ i) (hj : k ≠ Eq612Markov.nextSite i) :
    Eq612Markov.move r i x k = x k := by
  simp [Eq612Markov.move, Function.update_of_ne, hi, hj]

private def movePerm {L : ℕ} (hL : 2 ≤ L)
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (hr : ∀ i a b, r i (r i a b).1 (r i a b).2 = (a, b))
    (i : Fin L) : Equiv.Perm (Eq612Markov.Configuration L) :=
  Function.Involutive.toPerm (Eq612Markov.move r i) (by
    intro x
    funext k
    by_cases hi : k = i
    · subst k
      rw [move_left hL, move_left hL, move_right, hr]
    by_cases hj : k = Eq612Markov.nextSite i
    · subst k
      rw [move_right, move_left hL, move_right, hr]
    rw [move_other _ _ _ _ hi hj, move_other _ _ _ _ hi hj])

private theorem r_involutive (a b : Fin 3) :
    Eq612Markov.r (Eq612Markov.r a b).1 (Eq612Markov.r a b).2 = (a, b) := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem twisted_involutive {L : ℕ} (f : Equiv.Perm (Fin 3)) (i : Fin L)
    (a b : Fin 3) :
    Eq612Markov.twistedRule f i (Eq612Markov.twistedRule f i a b).1
      (Eq612Markov.twistedRule f i a b).2 = (a, b) := by
  by_cases hi : i.val + 1 = L <;> simp [Eq612Markov.twistedRule, hi]

private def originalPerm {L : ℕ} (hL : 2 ≤ L) :=
  movePerm hL (fun _ => Eq612Markov.r) (fun _ => r_involutive)

private def twistedPerm {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3)) :=
  movePerm hL (Eq612Markov.twistedRule f) (twisted_involutive f)

private theorem finrank_ker_of_matrix_similarity {A : Type*} [Fintype A] [DecidableEq A]
    (M N S T : Matrix A A ℝ) (hs : S * T = 1) (ht : T * S = 1)
    (h : S * M = N * S) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
  have hST (x : A → ℝ) : S.mulVec (T.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec]
  have hTS (x : A → ℝ) : T.mulVec (S.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  have hSM (x : A → ℝ) : S.mulVec (M.mulVec x) = N.mulVec (S.mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
  have hTN (x : A → ℝ) : M.mulVec (T.mulVec x) = T.mulVec (N.mulVec x) := by
    simpa only [hST, hTS] using congrArg (Matrix.mulVec T) (hSM (T.mulVec x))
  let e : LinearMap.ker M.mulVecLin ≃ₗ[ℝ] LinearMap.ker N.mulVecLin :=
    { toFun := fun x => ⟨S.mulVec x, by
        change N.mulVec (S.mulVec x.val) = 0
        rw [← hSM, show M.mulVec x.val = 0 from x.property, Matrix.mulVec_zero]⟩
      invFun := fun x => ⟨T.mulVec x, by
        change M.mulVec (T.mulVec x.val) = 0
        rw [hTN, show N.mulVec x.val = 0 from x.property, Matrix.mulVec_zero]⟩
      left_inv := fun x => Subtype.ext (hTS x)
      right_inv := fun x => Subtype.ext (hST x)
      map_add' := fun x y => Subtype.ext (S.mulVecLin.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (S.mulVecLin.map_smul c x.val) }
  exact e.finrank_eq

private theorem nextSite_of_internal {L : ℕ} (i : Fin L) (hi : i.val + 1 < L) :
    Eq612Markov.nextSite i = ⟨i.val + 1, hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

private def configurationOfWord {L : ℕ} (s : List (Fin 3)) (hs : s.length = L) :
    Eq612Markov.Configuration L :=
  fun j => s[j.val]'(by rw [hs]; exact j.isLt)

private theorem ofFn_configurationOfWord {L : ℕ} (s : List (Fin 3)) (hs : s.length = L) :
    List.ofFn (configurationOfWord s hs) = s := by
  apply List.ext_getElem
  · simpa using hs.symm
  · intro k h₁ h₂
    rw [List.getElem_ofFn]
    rfl

private theorem configurationOfWord_ofFn {L : ℕ} (x : Eq612Markov.Configuration L) :
    configurationOfWord (List.ofFn x) (List.length_ofFn) = x := by
  funext i
  simp [configurationOfWord]

private theorem move_word {L : ℕ} (hL : 2 ≤ L)
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (front tail : List (Fin 3)) (a b : Fin 3)
    (hs : (front ++ a :: b :: tail).length = L) :
    let i : Fin L := ⟨front.length, by simp at hs; omega⟩
    Eq612Markov.move r i (configurationOfWord (front ++ a :: b :: tail) hs) =
      configurationOfWord (front ++ (r i a b).1 :: (r i a b).2 :: tail) (by simpa using hs) := by
  dsimp only
  let i : Fin L := ⟨front.length, by simp at hs; omega⟩
  let x := configurationOfWord (front ++ a :: b :: tail) hs
  let y := configurationOfWord (front ++ (r i a b).1 :: (r i a b).2 :: tail) (by simpa using hs)
  change Eq612Markov.move r i x = y
  have hi : i.val + 1 < L := by
    simp [i] at hs ⊢
    omega
  let j : Fin L := ⟨i.val + 1, hi⟩
  have hj : Eq612Markov.nextSite i = j := nextSite_of_internal i hi
  have hx₁ : x i = a := by simp [x, i, configurationOfWord, List.getElem_append_right]
  have hx₂ : x j = b := by simp [x, j, i, configurationOfWord, List.getElem_append_right]
  funext k
  by_cases hk : k = i
  · subst k
    rw [move_left hL, hj, hx₁, hx₂]
    simp [y, i, configurationOfWord, List.getElem_append_right]
  by_cases hk' : k = j
  · subst k
    rw [← hj, move_right, hj, hx₁, hx₂]
    simp [y, j, i, configurationOfWord, List.getElem_append_right]
  rw [move_other _ _ _ _ hk (by simpa only [hj] using hk')]
  change (front ++ a :: b :: tail)[k.val]'_ =
    (front ++ (r i a b).1 :: (r i a b).2 :: tail)[k.val]'_
  by_cases hkfront : k.val < front.length
  · rw [List.getElem_append_left hkfront, List.getElem_append_left hkfront]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hkval : k.val ≠ i.val := fun h => hk (Fin.ext h)
    have hkval' : k.val ≠ j.val := fun h => hk' (Fin.ext h)
    have hktail : 2 ≤ k.val - front.length := by
      change k.val ≠ front.length at hkval
      change k.val ≠ front.length + 1 at hkval'
      omega
    obtain ⟨m, hm⟩ : ∃ m, k.val - front.length = m + 2 := ⟨k.val - front.length - 2, by omega⟩
    simp only [List.getElem_cons]
    split
    · omega
    · split <;> omega

-- Exchange zero and two at every second occupied site along the open chain.
private def parityLabel (p : Bool) (a : Fin 3) : Fin 3 :=
  if p then Equiv.swap (0 : Fin 3) 2 a else a

private def nextParity (p : Bool) (a : Fin 3) : Bool :=
  if a = 1 then p else !p

private def alternatingLabels : Bool → List (Fin 3) → List (Fin 3)
  | _, [] => []
  | p, a :: tail => parityLabel p a :: alternatingLabels (nextParity p a) tail

private theorem parityLabel_involutive (p : Bool) (a : Fin 3) :
    parityLabel p (parityLabel p a) = a := by
  cases p <;> fin_cases a <;> decide

private theorem nextParity_label (p : Bool) (a : Fin 3) :
    nextParity p (parityLabel p a) = nextParity p a := by
  cases p <;> fin_cases a <;> decide

theorem alternatingLabels_involutive (p : Bool) (letters : List (Fin 3)) :
    alternatingLabels p (alternatingLabels p letters) = letters := by
  induction letters generalizing p with
  | nil => rfl
  | cons a tail ih =>
    simp only [alternatingLabels, parityLabel_involutive, nextParity_label, ih]

private theorem alternatingLabels_length (p : Bool) (s : List (Fin 3)) :
    (alternatingLabels p s).length = s.length := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => simp [alternatingLabels, ih]

private def afterWord : Bool → List (Fin 3) → Bool
  | p, [] => p
  | p, a :: s => afterWord (nextParity p a) s

private theorem alternatingLabels_append (p : Bool) (s t : List (Fin 3)) :
    alternatingLabels p (s ++ t) = alternatingLabels p s ++ alternatingLabels (afterWord p s) t := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => simp [alternatingLabels, afterWord, ih]

private theorem alternatingLabels_swap (p : Bool) (a b : Fin 3) (tail : List (Fin 3)) :
    alternatingLabels p (b :: a :: tail) =
      (Eq612Markov.r (parityLabel p a) (parityLabel (nextParity p a) b)).1 ::
      (Eq612Markov.r (parityLabel p a) (parityLabel (nextParity p a) b)).2 ::
      alternatingLabels (nextParity (nextParity p a) b) tail := by
  cases p <;> fin_cases a <;> fin_cases b <;> rfl

private theorem wordPerm_congr {L : ℕ} (F : (s : List (Fin 3)) → s.length = L → β)
    (hF : ∀ (front tail : List (Fin 3)) (a b : Fin 3)
      (hs : (front ++ a :: b :: tail).length = L),
      F (front ++ a :: b :: tail) hs = F (front ++ b :: a :: tail) (by simpa using hs))
    {s t : List (Fin 3)} (h : s.Perm t) (hs : s.length = L) (ht : t.length = L) :
    F s hs = F t ht := by
  suffices hgen : ∀ (front : List (Fin 3)) (hs : (front ++ s).length = L)
      (ht : (front ++ t).length = L), F (front ++ s) hs = F (front ++ t) ht by
    exact hgen [] hs ht
  clear hs ht
  induction h with
  | nil => intros; rfl
  | cons a h ih =>
    intro front hs ht
    simpa only [List.append_assoc, List.singleton_append] using
      ih (front ++ [a]) (by simpa using hs) (by simpa using ht)
  | swap a b tail =>
    intro front hs ht
    exact hF front tail b a hs
  | @trans a b c hab hbc ih₁ ih₂ =>
    intro front hs ht
    have hm : (front ++ b).length = L := by
      simpa only [List.length_append, ← hab.length_eq] using hs
    exact (ih₁ front hs hm).trans (ih₂ front hm ht)

private abbrev originalComponents {L : ℕ} (hL : 2 ≤ L) :=
  Quot (moveRelation (originalPerm hL))

private abbrev twistedComponents {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3)) :=
  Quot (moveRelation (twistedPerm hL f))

private def originalClass {L : ℕ} (hL : 2 ≤ L) (s : List (Fin 3)) (hs : s.length = L) :
    originalComponents hL :=
  Quot.mk _ (configurationOfWord (alternatingLabels false s) (by simpa [alternatingLabels_length] using hs))

private def twistedClass {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3))
    (s : List (Fin 3)) (hs : s.length = L) : twistedComponents hL f :=
  Quot.mk _ (configurationOfWord s hs)

private def configurationFromList {L : ℕ} (s : List (Fin 3)) : Eq612Markov.Configuration L :=
  fun i => s[i.val]?.getD 1

private theorem configurationOfWord_eq_from {L : ℕ} (s : List (Fin 3)) (hs : s.length = L) :
    configurationOfWord s hs = configurationFromList s := by
  funext i
  have hi : i.val < s.length := by rw [hs]; exact i.isLt
  simp [configurationOfWord, configurationFromList, List.getElem?_eq_getElem hi]

private theorem originalClass_perm {L : ℕ} (hL : 2 ≤ L)
    {s t : List (Fin 3)} (h : s.Perm t) (hs : s.length = L) (ht : t.length = L) :
    originalClass hL s hs = originalClass hL t ht := by
  apply wordPerm_congr (originalClass hL) _ h hs ht
  intro front tail a b hl
  unfold originalClass
  simp only [configurationOfWord_eq_from, alternatingLabels_append false front]
  let p := afterWord false front
  let u := alternatingLabels false front
  let v := alternatingLabels (nextParity (nextParity p a) b) tail
  let c := parityLabel p a
  let d := parityLabel (nextParity p a) b
  have hu : (u ++ c :: d :: v).length = L := by
    simpa [u, v, alternatingLabels_length] using hl
  have hs₁ : alternatingLabels p (a :: b :: tail) = c :: d :: v := rfl
  have hs₂ : alternatingLabels p (b :: a :: tail) = (Eq612Markov.r c d).1 :: (Eq612Markov.r c d).2 :: v :=
    alternatingLabels_swap p a b tail
  change Quot.mk _ (configurationFromList (u ++ alternatingLabels p (a :: b :: tail))) =
    Quot.mk _ (configurationFromList (u ++ alternatingLabels p (b :: a :: tail)))
  rw [hs₁, hs₂]
  apply Quot.sound
  refine ⟨⟨u.length, by simp at hu; omega⟩, ?_⟩
  change Eq612Markov.move (fun _ => Eq612Markov.r) _ _ = _
  simpa only [configurationOfWord_eq_from] using (move_word hL (fun _ => Eq612Markov.r) u v c d hu)

private theorem twistedClass_perm {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3))
    {s t : List (Fin 3)} (h : s.Perm t) (hs : s.length = L) (ht : t.length = L) :
    twistedClass hL f s hs = twistedClass hL f t ht := by
  apply wordPerm_congr (twistedClass hL f) _ h hs ht
  intro front tail a b hl
  unfold twistedClass
  apply Quot.sound
  have hi : front.length + 1 < L := by simp at hl; omega
  refine ⟨⟨front.length, by omega⟩, ?_⟩
  change Eq612Markov.move (Eq612Markov.twistedRule f) _ _ = _
  simp only [configurationOfWord_eq_from]
  have he := move_word hL (Eq612Markov.twistedRule f) front tail a b hl
  dsimp only at he
  simp only [configurationOfWord_eq_from] at he
  have heRule : Eq612Markov.twistedRule f (⟨front.length, by omega⟩ : Fin L) a b = (b, a) :=
    ite_eq_right (Nat.ne_of_lt hi)
  rw [heRule] at he
  exact he

private theorem move_boundary_word {L : ℕ} (hL : 2 ≤ L)
    (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (a b : Fin 3) (middle : List (Fin 3))
    (hs : (a :: (middle ++ [b])).length = L) :
    let i : Fin L := ⟨L - 1, by omega⟩
    Eq612Markov.move r i (configurationOfWord (a :: (middle ++ [b])) hs) =
      configurationOfWord ((r i b a).2 :: (middle ++ [(r i b a).1])) (by simpa using hs) := by
  dsimp only
  let i : Fin L := ⟨L - 1, by omega⟩
  let j : Fin L := ⟨0, by omega⟩
  let x := configurationOfWord (a :: (middle ++ [b])) hs
  let y := configurationOfWord ((r i b a).2 :: (middle ++ [(r i b a).1])) (by simpa using hs)
  change Eq612Markov.move r i x = y
  have hm : middle.length + 2 = L := by simpa [Nat.add_assoc] using hs
  have hv : i.val = middle.length + 1 := by dsimp [i]; omega
  have hj : Eq612Markov.nextSite i = j := by
    apply Fin.ext
    change (L - 1 + 1) % L = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hx₁ : x i = b := by
    simp [x, configurationOfWord, hv, List.getElem_append_right]
  have hx₂ : x j = a := rfl
  funext k
  by_cases hk : k = i
  · subst k
    rw [move_left hL, hj, hx₁, hx₂]
    simp [y, configurationOfWord, hv, List.getElem_append_right]
  by_cases hk' : k = j
  · subst k
    rw [← hj, move_right, hj, hx₁, hx₂]
    rfl
  rw [move_other _ _ _ _ hk (by simpa only [hj] using hk')]
  have hkval : k.val ≠ i.val := fun h => hk (Fin.ext h)
  have hkval' : k.val ≠ 0 := fun h => hk' (Fin.ext h)
  have hkm : k.val - 1 < middle.length := by
    have := k.isLt
    omega
  change (a :: (middle ++ [b]))[k.val]'_ =
    ((r i b a).2 :: (middle ++ [(r i b a).1]))[k.val]'_
  simp [List.getElem_cons, hkval', List.getElem_append_left hkm]

private theorem sum_labels_move {L : ℕ} {A : Type*} [AddCommMonoid A]
    (hL : 2 ≤ L) (r : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (weight : Fin 3 → A)
    (hw : ∀ i a b, weight (r i a b).1 + weight (r i a b).2 = weight a + weight b)
    (i : Fin L) (x : Eq612Markov.Configuration L) :
    (∑ k, weight (Eq612Markov.move r i x k)) = ∑ k, weight (x k) := by
  classical
  let j := Eq612Markov.nextSite i
  have hj : j ≠ i := nextSite_ne hL i
  let u := (Finset.univ : Finset (Fin L)).erase i
  have hi : i ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ i
  have hju : j ∈ u := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
  change (∑ k ∈ u, weight (Eq612Markov.move r i x k)) + weight (Eq612Markov.move r i x i) =
    (∑ k ∈ u, weight (x k)) + weight (x i)
  rw [← Finset.sum_erase_add _ _ hju, ← Finset.sum_erase_add _ _ hju,
    add_assoc, add_assoc, add_comm (weight (Eq612Markov.move r i x j)), add_comm (weight (x j)),
    move_left hL, show Eq612Markov.move r i x j = _ from move_right r i x, hw]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [move_other r i k x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
    (Finset.ne_of_mem_erase hk)]

private def occupiedWeight (a : Fin 3) : ℕ := if a = 1 then 0 else 1
private def twoWeight (a : Fin 3) : ZMod 2 := if a = 2 then 1 else 0

private def originalStatistics {L : ℕ} (hL : 2 ≤ L) : originalComponents hL → ℕ × ZMod 2 :=
  Quot.lift (fun x => (∑ i, occupiedWeight (x i), ∑ i, twoWeight (x i))) (by
    intro x y h
    obtain ⟨i, rfl⟩ := h
    change ((∑ k, occupiedWeight (x k)), (∑ k, twoWeight (x k))) =
      ((∑ k, occupiedWeight (Eq612Markov.move (fun _ => Eq612Markov.r) i x k)),
        (∑ k, twoWeight (Eq612Markov.move (fun _ => Eq612Markov.r) i x k)))
    congr 1
    · symm
      apply sum_labels_move hL
      intro _ a b
      fin_cases a <;> fin_cases b <;> decide
    · symm
      apply sum_labels_move hL
      intro _ a b
      fin_cases a <;> fin_cases b <;> decide)

private theorem sum_labels_of_word {L : ℕ} {A : Type*} [AddCommMonoid A]
    (weight : Fin 3 → A) (s : List (Fin 3)) (hs : s.length = L) :
    (∑ i, weight (configurationOfWord s hs i)) = (s.map weight).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, ofFn_configurationOfWord]

private def originalRepresentativeWord {L : ℕ} : Option (Fin L × Bool) → List (Fin 3)
  | none => List.replicate L 1
  | some (m, p) =>
    (if p then 2 else 0) :: (List.replicate m.val 0 ++ List.replicate (L - (m.val + 1)) 1)

private theorem originalRepresentativeWord_length {L : ℕ} (a : Option (Fin L × Bool)) :
    (originalRepresentativeWord a).length = L := by
  cases a with
  | none => simp [originalRepresentativeWord]
  | some a =>
    have := a.1.isLt
    simp [originalRepresentativeWord]
    omega

-- Choose a representative for each nonzero occupancy and each parity, and one empty word.
private theorem original_lower_bound {L : ℕ} (hL : 2 ≤ L) :
    2 * L + 1 ≤ Nat.card (originalComponents hL) := by
  let f (a : Option (Fin L × Bool)) : originalComponents hL :=
    Quot.mk _ (configurationOfWord (originalRepresentativeWord a) (originalRepresentativeWord_length a))
  have hf : ∀ a, originalStatistics hL (f a) =
      match a with
      | none => (0, 0)
      | some (m, p) => (m.val + 1, if p then 1 else 0) := by
    intro a
    change ((∑ i, occupiedWeight (configurationOfWord _ _ i)),
      (∑ i, twoWeight (configurationOfWord _ _ i))) = _
    simp only [sum_labels_of_word]
    rcases a with _ | ⟨m, p⟩
    · simp [originalRepresentativeWord, occupiedWeight, twoWeight]
    · cases p <;> simp [originalRepresentativeWord, occupiedWeight, twoWeight, Nat.add_comm]
  have hinj : Function.Injective f := by
    intro a b h
    have e := congrArg (originalStatistics hL) h
    rw [hf, hf] at e
    rcases a with _ | ⟨m,p⟩ <;> rcases b with _ | ⟨n,q⟩
    · rfl
    · exact False.elim (by simpa using congrArg Prod.fst e)
    · exact False.elim (by simpa using congrArg Prod.fst e)
    · have hmn : m = n := Fin.ext (Nat.add_right_cancel (congrArg Prod.fst e))
      subst n
      have hpq : p = q := by
        cases p <;> cases q <;> simpa using congrArg Prod.snd e
      subst q
      rfl
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using Nat.card_le_card_of_injective f hinj

private theorem sum_indicator_eq_count (a : Fin 3) (s : List (Fin 3)) :
    (s.map (fun b => if b = a then (1 : ℕ) else 0)).sum = s.count a := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases h : b = a <;> simp [h, ih, Nat.add_comm]

private def untwistedCounts {L : ℕ} (hL : 2 ≤ L) (a : Fin 3) :
    twistedComponents hL (Equiv.refl _) → ℕ :=
  Quot.lift (fun x => (List.ofFn x).count a) (by
    intro x y h
    obtain ⟨i, rfl⟩ := h
    change (List.ofFn x).count a =
      (List.ofFn (Eq612Markov.move (Eq612Markov.twistedRule (Equiv.refl _)) i x)).count a
    have hs (x : Eq612Markov.Configuration L) :
        (List.ofFn x).count a = ∑ k, if x k = a then (1 : ℕ) else 0 := by
      rw [← sum_indicator_eq_count]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    rw [hs, hs]
    symm
    apply sum_labels_move hL (Eq612Markov.twistedRule (Equiv.refl _)) (fun b => if b = a then 1 else 0)
    intro j b c
    by_cases hj : j.val + 1 = L <;> simp [Eq612Markov.twistedRule, hj, Nat.add_comm])

private def untwistedToOriginal {L : ℕ} (hL : 2 ≤ L) :
    twistedComponents hL (Equiv.refl _) → originalComponents hL :=
  Quot.lift (fun x => originalClass hL (List.ofFn x) List.length_ofFn) (by
    intro x y h
    apply originalClass_perm hL _ List.length_ofFn List.length_ofFn
    apply List.perm_iff_count.mpr
    intro a
    exact congrArg (untwistedCounts hL a) (Quot.sound h))

private theorem gauge_replicate_ones (p : Bool) (n : ℕ) :
    alternatingLabels p (List.replicate n 1) = List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases p <;> simp [alternatingLabels, parityLabel, nextParity, Equiv.swap_apply_def,
      List.replicate_succ, ih]

private theorem ofFn_configurationFromList {L : ℕ} (s : List (Fin 3)) (hs : s.length = L) :
    List.ofFn (configurationFromList (L := L) s) = s := by
  rw [← configurationOfWord_eq_from s hs, ofFn_configurationOfWord]

-- The open chain relabeling induces a surjection. The cyclic bond identifies two different histograms.
private theorem original_lt_untwisted {L : ℕ} (hL : 3 ≤ L) :
    Nat.card (originalComponents (by omega : 2 ≤ L)) <
      Nat.card (twistedComponents (by omega : 2 ≤ L) (Equiv.refl _)) := by
  let h₂ : 2 ≤ L := by omega
  let φ := untwistedToOriginal h₂
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    let s := alternatingLabels false (List.ofFn x)
    have hs : s.length = L := by simp [s, alternatingLabels_length]
    refine ⟨twistedClass h₂ (Equiv.refl _) s hs, ?_⟩
    change originalClass h₂ (List.ofFn (configurationOfWord s hs)) List.length_ofFn = Quot.mk _ x
    simp only [originalClass, configurationOfWord_eq_from, ofFn_configurationFromList s hs]
    dsimp only [s]
    rw [alternatingLabels_involutive]
    rw [← configurationOfWord_eq_from (List.ofFn x) List.length_ofFn, configurationOfWord_ofFn]
  have hninj : ¬Function.Injective φ := by
    intro hinj
    let middle := (2 : Fin 3) :: List.replicate (L - 3) 1
    let u := (0 : Fin 3) :: (middle ++ [1])
    let v := (1 : Fin 3) :: (middle ++ [0])
    have hu : u.length = L := by simp [u, middle]; omega
    have hv : v.length = L := by simp [v, middle]; omega
    let s := alternatingLabels false u
    let t := alternatingLabels false v
    have hs : s.length = L := by simpa [s, alternatingLabels_length] using hu
    have ht : t.length = L := by simpa [t, alternatingLabels_length] using hv
    have he : φ (twistedClass h₂ (Equiv.refl _) s hs) = φ (twistedClass h₂ (Equiv.refl _) t ht) := by
      change originalClass h₂ (List.ofFn (configurationOfWord s hs)) List.length_ofFn =
        originalClass h₂ (List.ofFn (configurationOfWord t ht)) List.length_ofFn
      simp only [originalClass, configurationOfWord_eq_from, ofFn_configurationFromList s hs,
        ofFn_configurationFromList t ht]
      dsimp only [s, t]
      rw [alternatingLabels_involutive, alternatingLabels_involutive]
      apply Quot.sound
      refine ⟨⟨L - 1, by omega⟩, ?_⟩
      change Eq612Markov.move (fun _ => Eq612Markov.r) _ _ = _
      have hr : Eq612Markov.r 1 0 = (0, 1) := by decide
      have hm := move_boundary_word h₂ (fun _ => Eq612Markov.r) 0 1 middle hu
      dsimp only at hm
      simp only [configurationOfWord_eq_from] at hm
      rw [hr] at hm
      simpa only [u, v, Prod.fst, Prod.snd] using hm
    have hc := congrArg (untwistedCounts h₂ 2) (hinj he)
    change (List.ofFn (configurationOfWord s hs)).count 2 =
      (List.ofFn (configurationOfWord t ht)).count 2 at hc
    simp only [ofFn_configurationOfWord] at hc
    have hsu : s = 0 :: 0 :: (List.replicate (L - 3) 1 ++ [1]) := by
      change alternatingLabels false (0 :: 2 :: (List.replicate (L - 3) 1 ++ [1])) = _
      simp [alternatingLabels, parityLabel, nextParity, Equiv.swap_apply_def, alternatingLabels_append,
        gauge_replicate_ones]
    have htv : t = 1 :: 2 :: (List.replicate (L - 3) 1 ++ [2]) := by
      change alternatingLabels false (1 :: 2 :: (List.replicate (L - 3) 1 ++ [0])) = _
      have hp (p : Bool) : afterWord p (List.replicate (L - 3) (1 : Fin 3)) = p := by
        generalize L - 3 = n
        induction n with
        | zero => rfl
        | succ n ih => simpa [List.replicate_succ, afterWord, nextParity] using ih
      simp [alternatingLabels, parityLabel, nextParity, Equiv.swap_apply_def, alternatingLabels_append,
        gauge_replicate_ones, hp]
    simp [hsu, htv] at hc
    omega
  classical
  letI := Fintype.ofFinite (originalComponents h₂)
  letI := Fintype.ofFinite (twistedComponents h₂ (Equiv.refl _))
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective φ hsurj hninj

-- Use the first letter to compensate for applying the twist to one letter of the tail.
private theorem twistedClass_adjust {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3))
    (a b : Fin 3) (front tail : List (Fin 3))
    (hs : (a :: (front ++ b :: tail)).length = L) :
    twistedClass hL f (a :: (front ++ b :: tail)) hs =
      twistedClass hL f (f.symm a :: (front ++ f b :: tail)) (by simpa using hs) := by
  let middle := front ++ tail
  have hperm (x y : Fin 3) : (x :: (front ++ y :: tail)).Perm (y :: (middle ++ [x])) := by
    have hp : (front ++ y :: tail).Perm (y :: middle) := List.perm_middle
    apply (hp.cons x).trans
    apply (List.Perm.swap y x middle).trans
    exact (List.perm_append_comm (l₁ := [x]) (l₂ := middle)).cons y
  have h₁ := hperm a b
  have h₂ : (f.symm a :: (front ++ f b :: tail)).Perm (f.symm a :: (middle ++ [f b])) := by
    simpa only [middle, List.append_assoc, List.singleton_append] using
      ((List.perm_append_comm (l₁ := [f b]) (l₂ := tail)).append_left front).cons (f.symm a)
  have h₁len : (b :: (middle ++ [a])).length = L := h₁.length_eq.symm.trans hs
  have h₂len : (f.symm a :: (middle ++ [f b])).length = L := by
    simpa [middle] using h₁len
  calc
    _ = twistedClass hL f (b :: (middle ++ [a])) h₁len :=
      twistedClass_perm hL f h₁ hs h₁len
    _ = twistedClass hL f (f.symm a :: (middle ++ [f b])) h₂len := by
      unfold twistedClass
      apply Quot.sound
      refine ⟨⟨L - 1, by omega⟩, ?_⟩
      change Eq612Markov.move (Eq612Markov.twistedRule f) _ _ = _
      simp only [configurationOfWord_eq_from]
      have he := move_boundary_word hL (Eq612Markov.twistedRule f) b a middle h₁len
      dsimp only at he
      simp only [configurationOfWord_eq_from] at he
      have hr : Eq612Markov.twistedRule f (⟨L - 1, by omega⟩ : Fin L) a b =
          (f b, f.symm a) :=
        ite_eq_left (Nat.sub_add_cancel (by omega))
      rw [hr] at he
      simpa only [Prod.fst, Prod.snd] using he
    _ = _ := twistedClass_perm hL f h₂.symm h₂len _

private theorem twistedClass_normalize {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3))
    (P : Fin 3 → Prop) (hP : ∀ a, P a → P (f.symm a))
    (g : Fin 3 → Fin 3)
    (hg : ∀ b, g b = b ∨ g b = f b ∨ g b = f (f b))
    (tail front : List (Fin 3)) (a : Fin 3) (ha : P a)
    (hs : (a :: (front ++ tail)).length = L) :
    ∃ a' : Fin 3, P a' ∧
      twistedClass hL f (a :: (front ++ tail)) hs =
        twistedClass hL f (a' :: (front ++ tail.map g)) (by simpa using hs) := by
  induction tail generalizing front a with
  | nil => exact ⟨a, ha, rfl⟩
  | cons b tail ih =>
    have step : ∃ a₁ : Fin 3, P a₁ ∧
        twistedClass hL f (a :: (front ++ b :: tail)) hs =
          twistedClass hL f (a₁ :: (front ++ g b :: tail)) (by simpa using hs) := by
      rcases hg b with hb | hb | hb
      · refine ⟨a, ha, ?_⟩
        simp only [twistedClass, configurationOfWord_eq_from, hb]
      · refine ⟨f.symm a, hP a ha, ?_⟩
        simpa only [twistedClass, configurationOfWord_eq_from, hb] using
          twistedClass_adjust hL f a b front tail hs
      · refine ⟨f.symm (f.symm a), hP _ (hP a ha), ?_⟩
        have hmid : (f.symm a :: (front ++ f b :: tail)).length = L := by simpa using hs
        simpa only [twistedClass, configurationOfWord_eq_from, hb] using
          (twistedClass_adjust hL f a b front tail hs).trans
            (twistedClass_adjust hL f (f.symm a) (f b) front tail hmid)
    obtain ⟨a₁, ha₁, h₁⟩ := step
    have hmid : (a₁ :: ((front ++ [g b]) ++ tail)).length = L := by
      simpa [List.append_assoc] using hs
    obtain ⟨a₂, ha₂, h₂⟩ := ih (front ++ [g b]) a₁ ha₁ hmid
    refine ⟨a₂, ha₂, h₁.trans ?_⟩
    simpa only [twistedClass, configurationOfWord_eq_from, List.append_assoc,
      List.singleton_append, List.map_cons] using h₂

private theorem three_distinct_exhaust (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : Fin 3) :
    d = a ∨ d = b ∨ d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private theorem twistedClass_exists_word {L : ℕ} (hL : 2 ≤ L) (f : Equiv.Perm (Fin 3))
    (q : twistedComponents hL f) :
    ∃ (a : Fin 3) (tail : List (Fin 3)) (hs : (a :: tail).length = L),
      twistedClass hL f (a :: tail) hs = q := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  have hz : (List.ofFn x).length = L := List.length_ofFn
  cases hw : List.ofFn x with
  | nil =>
    rw [hw, List.length_nil] at hz
    omega
  | cons a tail =>
    rw [hw] at hz
    refine ⟨a, tail, hz, ?_⟩
    unfold twistedClass
    apply congrArg (Quot.mk _)
    apply List.ofFn_injective
    rw [ofFn_configurationOfWord, hw]

private theorem exists_third_label (a b : Fin 3) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

-- For a three-cycle, normalize the whole tail to zero.
private theorem twist_no_fixed_upper {L : ℕ} (hL : 2 ≤ L)
    (f : Equiv.Perm (Fin 3)) (hfixed : ∀ a, f a ≠ a) :
    Nat.card (twistedComponents hL f) ≤ 3 := by
  have h2 (a : Fin 3) : f (f a) ≠ a := by
    intro he
    obtain ⟨c, hca, hcb⟩ := exists_third_label a (f a)
    rcases three_distinct_exhaust a (f a) c (Ne.symm (hfixed a)) hca.symm hcb.symm (f c)
      with hc | hc | hc
    · exact hcb (f.injective (hc.trans he.symm))
    · exact hca (f.injective hc)
    · exact hfixed c hc
  have hnormalize (a : Fin 3) : 0 = a ∨ 0 = f a ∨ 0 = f (f a) :=
    three_distinct_exhaust a (f a) (f (f a)) (hfixed a).symm (h2 a).symm (hfixed (f a)).symm 0
  let repr (a : Fin 3) := twistedClass hL f (a :: List.replicate (L - 1) 0) (by simp; omega)
  have hsurj : Function.Surjective repr := by
    intro q
    obtain ⟨a, tail, hs, rfl⟩ := twistedClass_exists_word hL f q
    obtain ⟨a', _, h⟩ := twistedClass_normalize hL f (fun _ => True) (fun _ _ => trivial)
      (fun _ => 0) hnormalize tail [] a trivial hs
    refine ⟨a', ?_⟩
    have ht : tail.length = L - 1 := by simpa using (show tail.length = L - 1 by
      simp at hs
      omega)
    simpa [repr, twistedClass, configurationOfWord_eq_from, ht] using h.symm
  simpa using Nat.card_le_card_of_surjective repr hsurj

private theorem counts_two_labels (a c : Fin 3) (hac : a ≠ c) (s : List (Fin 3))
    (hs : ∀ x ∈ s, x = a ∨ x = c) :
    s.count a + s.count c = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hi := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    rcases hs x List.mem_cons_self with rfl | rfl
    · simp [hac]; omega
    · simp [hac.symm]; omega

-- For a transposition, normalize the tail using a fixed letter at the first site whenever one is present.
private theorem twist_one_fixed_upper {L : ℕ} (hL : 2 ≤ L)
    (f : Equiv.Perm (Fin 3)) (hfi : f ≠ Equiv.refl _)
    (c : Fin 3) (hc : f c = c) :
    Nat.card (twistedComponents hL f) ≤ L + 2 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ a := by
    by_contra! h
    exact hfi (Equiv.ext h)
  let b := f a
  have hac : a ≠ c := by
    rintro rfl
    exact ha hc
  have hbc : b ≠ c := fun h => hac (f.injective (h.trans hc.symm))
  have hex := three_distinct_exhaust a b c ha.symm hac hbc
  have hb : f b = a := by
    rcases hex (f b) with h | h | h
    · exact h
    · exact False.elim (ha (f.injective h))
    · exact False.elim (hbc (f.injective (h.trans hc.symm)))
  let norm (x : Fin 3) := if x = c then c else a
  have hnormalize (x : Fin 3) : norm x = x ∨ norm x = f x ∨ norm x = f (f x) := by
    rcases hex x with rfl | rfl | rfl
    · simp [norm, hac]
    · simp [norm, hbc, hb]
    · simp [norm]
  let rep (k : Fin L ⊕ Bool) : twistedComponents hL f :=
    match k with
    | Sum.inl k => twistedClass hL f
        (c :: (List.replicate (L - 1 - k.val) a ++ List.replicate k.val c)) (by
          have := k.isLt
          simp
          omega)
    | Sum.inr p => twistedClass hL f ((if p then b else a) :: List.replicate (L - 1) a) (by
        simp
        omega)
  have hsurj : Function.Surjective rep := by
    intro q
    obtain ⟨x, tail, hs, rfl⟩ := twistedClass_exists_word hL f q
    by_cases hmem : c ∈ x :: tail
    · obtain ⟨front, rest, he⟩ := List.append_of_mem hmem
      have hp : (x :: tail).Perm (c :: (front ++ rest)) := by
        rw [he]
        exact List.perm_middle
      have hw : (c :: (front ++ rest)).length = L := hp.length_eq.symm.trans hs
      have hclosed : ∀ x, x = c → f.symm x = c := fun x hx => by
        rw [hx, ← hc, f.symm_apply_apply, hc]
      obtain ⟨anchor, han, hnorm⟩ := twistedClass_normalize hL f (fun x => x = c)
        hclosed norm hnormalize (front ++ rest) [] c rfl hw
      subst anchor
      let v := (front ++ rest).map norm
      have hv : v.length = L - 1 := by
        simp only [v, List.length_map]
        simp only [List.length_cons] at hw
        omega
      have hvcolors (z : Fin 3) (hz : z ∈ v) : z = a ∨ z = c := by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
        by_cases hy : y = c <;> simp [norm, hy]
      let k : Fin L := ⟨v.count c, by have := List.count_le_length (a := c) (l := v); omega⟩
      have hcanon : v.Perm (List.replicate (L - 1 - k.val) a ++ List.replicate k.val c) := by
        apply (List.perm_replicate_append_replicate hac).mpr
        have hc' := counts_two_labels a c hac v hvcolors
        refine ⟨by dsimp [k]; omega, rfl, ?_⟩
        intro z hz
        rcases hvcolors z hz with rfl | rfl <;> simp
      refine ⟨Sum.inl k, ?_⟩
      change twistedClass hL f _ _ = twistedClass hL f _ _
      exact ((twistedClass_perm hL f hp hs hw).trans
        (hnorm.trans (twistedClass_perm hL f (hcanon.cons c) _ _))).symm
    · have hxc : x ≠ c := fun e => hmem (by simp [e])
      have hclosed (z : Fin 3) (hz : z ≠ c) : f.symm z ≠ c := by
        intro h
        exact hz ((f.symm_apply_eq).mp h |>.trans hc)
      obtain ⟨anchor, han, hnorm⟩ := twistedClass_normalize hL f (fun x => x ≠ c)
        hclosed norm hnormalize tail [] x hxc hs
      have htail : tail.map norm = List.replicate (L - 1) a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp at hs; simp; omega, ?_⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have hyc : y ≠ c := fun e => hmem (by simp [← e, hy])
        simp [norm, hyc]
      rcases hex anchor with h | h | h
      · refine ⟨Sum.inr false, ?_⟩
        simpa [rep, twistedClass, configurationOfWord_eq_from, htail, h] using hnorm.symm
      · refine ⟨Sum.inr true, ?_⟩
        simpa [rep, twistedClass, configurationOfWord_eq_from, htail, h] using hnorm.symm
      · exact (han h).elim
  simpa using Nat.card_le_card_of_surjective rep hsurj

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro L hL f h
  obtain ⟨S, T, hS, hT, hST⟩ := h
  let h₂ : 2 ≤ L := by omega
  have hsim := finrank_ker_of_matrix_similarity _ _ S T hS hT hST
  rw [generator_kernel_finrank _ (originalPerm h₂) (fun _ _ => rfl),
    generator_kernel_finrank _ (twistedPerm h₂ f) (fun _ _ => rfl)] at hsim
  change Nat.card (originalComponents h₂) = Nat.card (twistedComponents h₂ f) at hsim
  by_cases hi : f = Equiv.refl _
  · subst f
    exact (Nat.ne_of_lt (original_lt_untwisted (by omega : 3 ≤ L))) hsim
  have hlow := original_lower_bound h₂
  by_cases hf : ∃ c, f c = c
  · obtain ⟨c, hc⟩ := hf
    have hhigh := twist_one_fixed_upper h₂ f hi c hc
    omega
  · have hhigh := twist_no_fixed_upper h₂ f (fun a h => hf ⟨a, h⟩)
    omega
