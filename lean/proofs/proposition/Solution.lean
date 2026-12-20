import Target

open Finset Filter

private def reverseBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => 2 ^ t * (x % 2) + reverseBits t (x / 2)

private theorem reverseBits_bound (t x : ℕ) : reverseBits t x < 2 ^ t := by
  induction t generalizing x with
  | zero => simp [reverseBits]
  | succ t ih =>
    have h := ih (x / 2)
    have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hm with h0 | h1
    · simp [reverseBits, h0, pow_succ]
      omega
    · simp [reverseBits, h1, pow_succ]
      omega

private theorem reverseBits_inj (t x y : ℕ) (hx : x < 2 ^ t) (hy : y < 2 ^ t)
    (h : reverseBits t x = reverseBits t y) : x = y := by
  induction t generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ t ih =>
    rw [reverseBits, reverseBits] at h
    have h₁ := reverseBits_bound t (x / 2)
    have h₂ := reverseBits_bound t (y / 2)
    have hp : x % 2 = y % 2 := by
      have hm₁ : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hm₂ : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hm₁ with ha | ha <;> rcases hm₂ with hb | hb <;> simp [ha, hb] at h ⊢ <;> omega
    have hxy : x / 2 = y / 2 := by
      rw [pow_succ] at hx hy
      apply ih _ _ (by omega) (by omega)
      rw [hp] at h
      omega
    omega

private theorem reverseBits_noThree (t x y z : ℕ) (h : x + z = 2 * y)
    (hxy : reverseBits t x < reverseBits t y) (hyz : reverseBits t y < reverseBits t z) :
    False := by
  induction t generalizing x y z with
  | zero => simp [reverseBits] at hxy
  | succ t ih =>
    rw [reverseBits, reverseBits] at hxy hyz
    have h₁ := reverseBits_bound t (x / 2)
    have h₂ := reverseBits_bound t (y / 2)
    have h₃ := reverseBits_bound t (z / 2)
    have hp : x % 2 = z % 2 := by omega
    have hq : x % 2 = y % 2 := by
      have hm₁ : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hm₂ : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hm₁ with ha | ha <;> rcases hm₂ with hb | hb <;>
        simp [← hp, ha, hb] at hxy hyz ⊢ <;> omega
    rw [hq] at hxy
    rw [← hp, hq] at hyz
    exact ih (x / 2) (y / 2) (z / 2) (by omega) (by omega) (by omega)

private def scale (k : ℕ) : ℕ := 32 ^ k

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private theorem scale_succ (k : ℕ) : scale (k + 1) = 32 * scale k := by
  simp [scale, pow_succ, Nat.mul_comm]

private theorem scale_le {i j : ℕ} (h : i ≤ j) : scale i ≤ scale j :=
  Nat.pow_le_pow_right (by decide) h

private def pieces (m : ℕ) : Finset ℕ :=
  Icc (5 * m) (8 * m) ∪ Icc (17 * m) (32 * m)

private theorem pieces_bounds {m x : ℕ} (hx : x ∈ pieces m) : 5 * m ≤ x ∧ x ≤ 32 * m := by
  simp only [pieces, mem_union, mem_Icc] at hx
  omega

private theorem pieces_low_or_high {m x : ℕ} (hx : x ∈ pieces m) : x ≤ 8 * m ∨ 17 * m ≤ x := by
  simp only [pieces, mem_union, mem_Icc] at hx
  omega

private theorem noCrossing {m x y z : ℕ} (hm : 0 < m)
    (hxy : x < y) (_hyz : y < z) (hx : 0 < x) (hx' : x ≤ m)
    (hz : z ∈ pieces m) (hy : y ≤ m ∨ y ∈ pieces m) (hap : x + z = 2 * y) : False := by
  have hzb := pieces_bounds hz
  rcases hy with hy | hy
  · omega
  · simp only [pieces, mem_union, mem_Icc] at hy
    rcases hy with h | h
    · have hzh := pieces_low_or_high hz
      omega
    · omega

private def Blocks := Σ k : ℕ, {x : ℕ // x ∈ pieces (scale k)}

private def blockValue (u : Blocks) : ℕ := u.2.1

private theorem value_pos (u : Blocks) : 0 < blockValue u := by
  have h := pieces_bounds u.2.2
  have hm := scale_pos u.1
  change 0 < u.2.1
  omega

private theorem value_le_scale {u : Blocks} {k : ℕ} (h : u.1 < k) : blockValue u ≤ scale k := by
  have h₁ := (pieces_bounds u.2.2).2
  have h₂ := scale_le (show u.1 + 1 ≤ k by omega)
  rw [scale_succ] at h₂
  exact h₁.trans h₂

private theorem value_lt {u v : Blocks} (h : u.1 < v.1) : blockValue u < blockValue v := by
  have hu := value_le_scale h
  have hv := (pieces_bounds v.2.2).1
  have hm := scale_pos v.1
  change _ < v.2.1
  omega

private theorem value_inj : Function.Injective blockValue := by
  intro u v h
  have hidx : u.1 = v.1 := by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hlt
    · exact False.elim ((value_lt hlt).ne h)
    · exact heq
    · exact False.elim ((value_lt hlt).ne h.symm)
  cases u with
  | mk i x =>
    cases v with
    | mk j y =>
      change i = j at hidx
      subst j
      congr
      exact Subtype.ext h

private def width (k : ℕ) : ℕ := 5 * (k + 1) + 1

private theorem value_lt_width (u : Blocks) : blockValue u < 2 ^ width u.1 := by
  have h := (pieces_bounds u.2.2).2
  change u.2.1 ≤ 32 * scale u.1 at h
  rw [← scale_succ] at h
  have hp : 2 ^ width u.1 = 2 * scale (u.1 + 1) := by
    rw [width, pow_succ, pow_mul]
    change 32 ^ (u.1 + 1) * 2 = 2 * scale (u.1 + 1)
    exact Nat.mul_comm _ _
  rw [hp]
  have hh := scale_pos (u.1 + 1)
  change u.2.1 < _
  omega

private def blockRank (u : Blocks) : ℕ :=
  2 ^ width u.1 + reverseBits (width u.1) (blockValue u)

private theorem rank_lt {u v : Blocks} (h : u.1 < v.1) : blockRank u < blockRank v := by
  have hu := reverseBits_bound (width u.1) (blockValue u)
  have hm : width u.1 + 1 ≤ width v.1 := by
    unfold width
    omega
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hm
  rw [pow_succ] at hp
  unfold blockRank
  omega

private theorem rank_inj : Function.Injective blockRank := by
  intro u v h
  have hidx : u.1 = v.1 := by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hlt
    · exact False.elim ((rank_lt hlt).ne h)
    · exact heq
    · exact False.elim ((rank_lt hlt).ne h.symm)
  apply value_inj
  have hx := value_lt_width u
  have hy := value_lt_width v
  unfold blockRank at h
  rw [hidx] at h hx
  exact reverseBits_inj _ _ _ hx hy (by omega)

private theorem blocks_infinite : Infinite Blocks := by
  let f (k : ℕ) : Blocks := ⟨k, 5 * scale k, by
    apply mem_union_left
    exact mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  exact Infinite.of_injective f (fun _ _ h => congrArg Sigma.fst h)

private theorem rankNoThree (a b c : Blocks) (hab : blockRank a < blockRank b)
    (hbc : blockRank b < blockRank c) :
    blockValue a + blockValue c ≠ 2 * blockValue b := by
  intro he
  have hij : a.1 ≤ b.1 := le_of_not_gt fun h => (not_lt_of_ge hab.le) (rank_lt h)
  have hjk : b.1 ≤ c.1 := le_of_not_gt fun h => (not_lt_of_ge hbc.le) (rank_lt h)
  by_cases ha : a.1 < c.1
  · have hac := value_lt ha
    have hab' : blockValue a < blockValue b := by omega
    have hbc' : blockValue b < blockValue c := by omega
    refine noCrossing (scale_pos c.1) hab' hbc' (value_pos a) (value_le_scale ha) c.2.2 ?_ he
    rcases hjk.lt_or_eq with hb | hb
    · exact Or.inl (value_le_scale hb)
    · exact Or.inr (hb ▸ b.2.2)
  · have h₁ : a.1 = c.1 := by omega
    have h₂ : b.1 = c.1 := by omega
    unfold blockRank at hab hbc
    rw [h₁, h₂] at hab
    rw [h₂] at hbc
    exact reverseBits_noThree (width c.1) _ _ _ he (by omega) (by omega)

private theorem blocksThreeFree : leSaulnierVijayThreeFree (Set.range blockValue) := by
  let _ : Infinite Blocks := blocks_infinite
  let r : Blocks ≃ Set.range blockRank := Equiv.ofInjective _ rank_inj
  let v : Blocks ≃ Set.range blockValue := Equiv.ofInjective _ value_inj
  let _ : Infinite (Set.range blockRank) := Infinite.of_injective r r.injective
  let o := Nat.Subtype.orderIsoOfNat (Set.range blockRank)
  let e := (o.toEquiv.trans r.symm).trans v
  refine Or.inr ⟨e, fun i j k hi hj => ?_⟩
  have hrank (ii : ℕ) : blockRank (r.symm (o ii)) = (o ii).val :=
    congrArg Subtype.val (r.apply_symm_apply (o ii))
  have hij : blockRank (r.symm (o i)) < blockRank (r.symm (o j)) := by
    rw [hrank, hrank]
    exact o.strictMono hi
  have hjk : blockRank (r.symm (o j)) < blockRank (r.symm (o k)) := by
    rw [hrank, hrank]
    exact o.strictMono hj
  exact rankNoThree _ _ _ hij hjk

private theorem pieces_card (m : ℕ) (hm : 0 < m) : (pieces m).card = 18 * m + 2 := by
  have hdisj : Disjoint (Icc (5 * m) (8 * m)) (Icc (17 * m) (32 * m)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h₁ := (mem_Icc.mp hx).2
    have h₂ := (mem_Icc.mp hy).1
    omega
  rw [pieces, card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]
  omega

private noncomputable def ratio (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact (((Icc 1 (n+1)).filter (fun x => x ∈ S)).card : ℝ) / (↑(n+1) : ℝ)

private theorem ratio_nonneg (S : Set ℕ) (n : ℕ) : 0 ≤ ratio S n := by
  unfold ratio
  positivity

private theorem ratio_le_one (S : Set ℕ) (n : ℕ) : ratio S n ≤ 1 := by
  classical
  unfold ratio
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  have h := card_filter_le (s := Icc 1 (n + 1)) (fun x => x ∈ S)
  rw [Nat.card_Icc] at h
  exact_mod_cast (show _ ≤ n + 1 by simpa using h)

private theorem denselyManyBlocks :
    ∃ᶠ n in (atTop : Filter ℕ), (9 / 16 : ℝ) ≤ ratio (Set.range blockValue) n := by
  classical
  rw [frequently_atTop]
  intro k
  let M := scale k
  let N := 32 * M
  have hm : 0 < M := scale_pos k
  have hN : 0 < N := by unfold N; omega
  refine ⟨N - 1, ?_, ?_⟩
  · have hk : k < scale k := Nat.lt_pow_self (by decide : 1 < 32)
    change k < M at hk
    unfold N
    omega
  · have hEq : N - 1 + 1 = N := by omega
    unfold ratio
    rw [hEq]
    have hsub : pieces M ⊆ (Icc 1 N).filter (fun x => x ∈ Set.range blockValue) := by
      intro x hx
      have h := pieces_bounds hx
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega, h.2⟩, ?_⟩
      exact ⟨⟨k, x, hx⟩, rfl⟩
    have hcard := card_le_card hsub
    rw [pieces_card M hm] at hcard
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    have hcast : (↑(18 * M + 2) : ℝ) ≤
        (((Icc 1 N).filter (fun x => x ∈ Set.range blockValue)).card : ℝ) := by
      exact_mod_cast hcard
    have hnum : (9 / 16 : ℝ) * (N : ℝ) = 18 * (M : ℝ) := by
      unfold N
      push_cast
      ring
    rw [hnum]
    push_cast at hcast
    linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let S := Set.range blockValue
  have hd : (9 / 16 : ℝ) ≤ leSaulnierVijayUpperDensity S := by
    change (9 / 16 : ℝ) ≤ limsup (ratio S) atTop
    exact le_limsup_of_frequently_le denselyManyBlocks
      ⟨1, eventually_map.mpr (Eventually.of_forall (ratio_le_one S))⟩
  have hbounded : BddAbove {d : ℝ | ∃ T : Set ℕ, T ⊆ Set.Ioi (0 : ℕ) ∧
      leSaulnierVijayThreeFree T ∧ d = leSaulnierVijayUpperDensity T} := by
    refine ⟨1, ?_⟩
    rintro d ⟨T, -, -, rfl⟩
    change limsup (ratio T) atTop ≤ 1
    exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (ratio_nonneg T))
      (Eventually.of_forall (ratio_le_one T))
  have hmem : leSaulnierVijayUpperDensity S ∈ {d : ℝ | ∃ T : Set ℕ, T ⊆ Set.Ioi (0 : ℕ) ∧
      leSaulnierVijayThreeFree T ∧ d = leSaulnierVijayUpperDensity T} := by
    refine ⟨S, ?_, blocksThreeFree, rfl⟩
    rintro _ ⟨u, rfl⟩
    exact value_pos u
  have hcontra : (9 / 16 : ℝ) ≤ leSaulnierVijayAlphaThree := hd.trans (le_csSup hbounded hmem)
  change leSaulnierVijayAlphaThree = (1 / 2 : ℝ) at h
  rw [h] at hcontra
  norm_num at hcontra
