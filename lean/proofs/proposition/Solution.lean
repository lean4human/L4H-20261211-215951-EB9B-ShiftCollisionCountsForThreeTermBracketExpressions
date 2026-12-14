import Target

private def ShiftCollision.w (a d n : ℕ) : ℕ :=
  n + a * (n / a) + (a + d) * (n / d)

private def ShiftCollision.h (a d : ℕ) : ℕ :=
  (3 * d + a) * a

private def ShiftCollision.carry (d l r : ℕ) : ℕ :=
  if d ≤ r + l % d then 1 else 0

private def ShiftCollision.weight (d l e : ℕ) : ℕ :=
  if e = 0 then d - l % d else l % d

private theorem ShiftCollision.strict (a d : ℕ) : StrictMono (w a d) := by
  intro n m hnm
  unfold w
  have ha := Nat.mul_le_mul_left a (Nat.div_le_div_right (c := a) hnm.le)
  have hd := Nat.mul_le_mul_left (a + d) (Nat.div_le_div_right (c := d) hnm.le)
  omega

private theorem ShiftCollision.period {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n j : ℕ) :
    w a d (n + a * d * j) = w a d n + h a d * j := by
  have ea : (n + a * d * j) / a = n / a + d * j := by
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ ha]
  have ed : (n + a * d * j) / d = n / d + a * j := by
    rw [Nat.mul_comm a d, Nat.mul_assoc, Nat.add_mul_div_left _ _ hd]
  unfold w h
  rw [ea, ed]
  ring

private theorem ShiftCollision.carry_lt (d l r : ℕ) : carry d l r < 2 := by
  unfold carry
  split <;> decide

private theorem ShiftCollision.offset {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n l : ℕ) :
    w a d (n + l) = w a d n +
      (w a d l + a * carry a l (n % a) + (a + d) * carry d l (n % d)) := by
  unfold w carry
  rw [Nat.add_div ha, Nat.add_div hd]
  ring

private theorem ShiftCollision.offset_lt {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n l : ℕ)
    (hl : l < a * d) :
    w a d l + a * carry a l (n % a) + (a + d) * carry d l (n % d) < h a d := by
  have hh := period ha hd n 1
  have hlt := strict a d (show n + l < n + a * d * 1 by simpa using Nat.add_lt_add_left hl n)
  rw [offset ha hd, hh, Nat.mul_one] at hlt
  omega

-- Translate the second index by whole periods. The realized difference over the remaining offset is less than one heap period.
private theorem ShiftCollision.shift_iff {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n k : ℕ) :
    (∃ m, w a d m = w a d n + k) ↔
      ∃ l < a * d, w a d (n + l) = w a d n + k % h a d := by
  have hq : 0 < a * d := Nat.mul_pos ha hd
  have hh : 0 < h a d := Nat.mul_pos (by omega) ha
  constructor
  · rintro ⟨m, hm⟩
    have hnm : n ≤ m := (strict a d).le_iff_le.mp (by omega)
    let l := (m - n) % (a * d)
    let s := (m - n) / (a * d)
    have hl : l < a * d := Nat.mod_lt _ hq
    have hm' : m = n + l + a * d * s := by
      have := Nat.mod_add_div (m - n) (a * d)
      dsimp [l, s]
      omega
    rw [hm', period ha hd, offset ha hd] at hm
    let c := w a d l + a * carry a l (n % a) + (a + d) * carry d l (n % d)
    have hk : k = c + h a d * s := by dsimp [c]; omega
    have ht : k % h a d = c := by
      rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (offset_lt ha hd n l hl)]
    exact ⟨l, hl, by rw [offset ha hd, ht]⟩
  · rintro ⟨l, _, hl⟩
    refine ⟨n + l + a * d * (k / h a d), ?_⟩
    rw [period ha hd, hl, Nat.add_assoc, Nat.mod_add_div]

private theorem ShiftCollision.residues (a d r j : ℕ) :
    (r + a * d * j) % a = r % a ∧ (r + a * d * j) % d = r % d := by
  constructor
  · rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.mul_comm a d, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem ShiftCollision.offset_iff {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n l t : ℕ) :
    w a d (n + l) = w a d n + t ↔
      t = w a d l + a * carry a l (n % a) + (a + d) * carry d l (n % d) := by
  rw [offset ha hd]
  omega

private theorem ShiftCollision.unique_offset {a d n l l' t : ℕ}
    (hl : w a d (n + l) = w a d n + t) (hl' : w a d (n + l') = w a d n + t) : l = l' := by
  have := (strict a d).injective (hl.trans hl'.symm)
  omega

private def ShiftCollision.carryRange (d l e : ℕ) : Finset ℕ :=
  if e = 0 then Finset.range (d - l % d) else Finset.Ico (d - l % d) d

private theorem ShiftCollision.mem_carryRange {d l e r : ℕ} (he : e < 2) :
    r ∈ carryRange d l e ↔ r < d ∧ carry d l r = e := by
  unfold carryRange carry
  by_cases hz : e = 0
  · subst e
    simp only [ite_true, Finset.mem_range]
    split <;> omega
  · have e1 : e = 1 := by omega
    subst e
    simp only [Nat.one_ne_zero, ite_false, Finset.mem_Ico]
    split <;> omega

private theorem ShiftCollision.card_carryRange {d : ℕ} (hd : 0 < d) (l e : ℕ) :
    (carryRange d l e).card = weight d l e := by
  unfold carryRange weight
  split
  · exact Finset.card_range _
  · rw [Nat.card_Ico]
    have := Nat.mod_lt l hd
    omega

-- Coprimality identifies one index period with the product of the two residue ranges.
private theorem ShiftCollision.card_carries {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (l u v : ℕ) (hu : u < 2) (hv : v < 2) :
    ((Finset.range (a * d)).filter (fun n =>
      carry a l (n % a) = u ∧ carry d l (n % d) = v)).card =
        weight a l u * weight d l v := by
  rw [← card_carryRange ha l u, ← card_carryRange hd l v, ← Finset.card_product]
  apply Finset.card_bij (fun n _ => (n % a, n % d))
  · intro n hn
    have hf := (Finset.mem_filter.mp hn).2
    exact Finset.mem_product.mpr
      ⟨(mem_carryRange hu).mpr ⟨Nat.mod_lt n ha, hf.1⟩,
       (mem_carryRange hv).mpr ⟨Nat.mod_lt n hd, hf.2⟩⟩
  · intro n hn m hm hnm
    have hna : n ≡ m [MOD a] := congrArg Prod.fst hnm
    have hnd : n ≡ m [MOD d] := congrArg Prod.snd hnm
    have he := Nat.mod_lcm hna hnd
    rw [hc.lcm_eq_mul] at he
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hm' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    change n % (a * d) = m % (a * d) at he
    rwa [Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hm'] at he
  · rintro ⟨r, s⟩ hrs
    have hr := (mem_carryRange hu).mp (Finset.mem_product.mp hrs).1
    have hs := (mem_carryRange hv).mp (Finset.mem_product.mp hrs).2
    let n := Nat.chineseRemainder hc r s
    have hna : n.val % a = r := (show n.val % a = r % a from n.property.1).trans (Nat.mod_eq_of_lt hr.1)
    have hnd : n.val % d = s := (show n.val % d = s % d from n.property.2).trans (Nat.mod_eq_of_lt hs.1)
    refine ⟨n.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Prod.ext hna hnd⟩
    · exact Nat.chineseRemainder_lt_mul hc r s ha.ne' hd.ne'
    · rw [hna, hnd]
      exact ⟨hr.2, hs.2⟩

private theorem ShiftCollision.sum_offsets (a d : ℕ)
    (n t : ℕ) :
    (if ∃ l < a * d, w a d (n + l) = w a d n + t then 1 else 0) =
      ∑ l ∈ Finset.range (a * d), if w a d (n + l) = w a d n + t then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨l, hl, h⟩ := hx
    rw [Finset.sum_eq_single l]
    · simp [h]
    · intro l' _ hne
      exact ite_eq_right (fun he => hne (unique_offset he h))
    · simp [hl]
  · symm
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (fun he => hx ⟨l, Finset.mem_range.mp hl, he⟩)

private theorem ShiftCollision.sum_cells {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (n l t : ℕ) :
    (if w a d (n + l) = w a d n + t then 1 else 0) =
      ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2,
        if t = w a d l + a * u + (a + d) * v then
          if carry a l (n % a) = u ∧ carry d l (n % d) = v then 1 else 0
        else 0 := by
  rw [Finset.sum_eq_single (carry a l (n % a)), Finset.sum_eq_single (carry d l (n % d))]
  · simp [offset_iff ha hd]
  · intro v _ hv
    by_cases h : t = w a d l + a * carry a l (n % a) + (a + d) * v
    · simp [h, Ne.symm hv]
    · simp [h]
  · intro hmiss
    exact (hmiss (Finset.mem_range.mpr (carry_lt _ _ _))).elim
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : t = w a d l + a * u + (a + d) * v
    · simp [h, Ne.symm hu]
    · simp [h]
  · intro hmiss
    exact (hmiss (Finset.mem_range.mpr (carry_lt _ _ _))).elim

-- Count by starting index and offset, then exchange the sums to count by offset and carries.
private theorem ShiftCollision.card_offsets {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (t : ℕ) :
    ((Finset.range (a * d)).filter (fun n =>
      ∃ l < a * d, w a d (n + l) = w a d n + t)).card =
      ∑ l ∈ Finset.range (a * d), ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2,
        if t = w a d l + a * u + (a + d) * v then weight a l u * weight d l v else 0 := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [sum_offsets a d, sum_cells ha hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases he : t = w a d l + a * u + (a + d) * v
  · simp only [he, ite_true]
    rw [← card_carries ha hd hc l u v (Finset.mem_range.mp hu) (Finset.mem_range.mp hv),
      Finset.card_eq_sum_ones, Finset.sum_filter]
  · simp [he]

private def ShiftCollision.collides (a d k x : ℕ) : Prop :=
  (∃ n, w a d n = x) ∧ (∃ m, w a d m = x + k)

private theorem ShiftCollision.normalized {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (r j k : ℕ) :
    collides a d k (w a d (r + a * d * j)) ↔
      ∃ l < a * d, w a d (r + l) = w a d r + k % h a d := by
  unfold collides
  rw [and_iff_right (show ∃ n, w a d n = w a d (r + a * d * j) from ⟨_, rfl⟩)]
  rw [shift_iff ha hd]
  have ⟨hra, hrd⟩ := residues a d r j
  simp only [offset_iff ha hd, hra, hrd]

private theorem ShiftCollision.period_start {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    w a d (a * d * j) = j * h a d := by
  simpa [w, Nat.mul_comm (h a d) j] using period ha hd 0 j

-- Index monotonicity identifies the heap interval with the corresponding block of indices.
private theorem ShiftCollision.card_period {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (k j : ℕ) :
    letI : DecidablePred (collides a d k) := fun x => Classical.propDecidable (collides a d k x)
    ((Finset.Ico (j * h a d) ((j + 1) * h a d)).filter (collides a d k)).card =
      ((Finset.range (a * d)).filter (fun n =>
        ∃ l < a * d, w a d (n + l) = w a d n + k % h a d)).card := by
  classical
  symm
  apply Finset.card_bij (fun r _ => w a d (r + a * d * j))
  · intro r hr
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    have hr' := Finset.mem_range.mp hr
    have hb : w a d (a * d * j) ≤ w a d (r + a * d * j) :=
      (strict a d).monotone (by omega)
    have ht : w a d (r + a * d * j) < w a d (a * d * (j + 1)) :=
      strict a d (by rw [Nat.mul_add, Nat.mul_one]; omega)
    rw [period_start ha hd] at hb ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb, ht⟩, (normalized ha hd r j k).mpr hc⟩
  · intro r _ s _ hrs
    have := (strict a d).injective hrs
    omega
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hn, hm⟩ := Finset.mem_Ico.mp hx
    obtain ⟨n, rfl⟩ := hc.1
    rw [← period_start ha hd j] at hn
    rw [← period_start ha hd (j + 1)] at hm
    have hn' := (strict a d).le_iff_le.mp hn
    have hm' := (strict a d).lt_iff_lt.mp hm
    let r := n - a * d * j
    have hr : r < a * d := by dsimp [r]; rw [Nat.mul_add, Nat.mul_one] at hm'; omega
    have hn'' : r + a * d * j = n := by dsimp [r]; omega
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, (normalized ha hd r j k).mp ?_⟩, ?_⟩
    · rwa [hn'']
    · rw [hn'']

private theorem ShiftCollision.exists_collision {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (k : ℕ) :
    (∃ x, collides a d k x) ↔
      0 < ((Finset.range (a * d)).filter (fun n =>
        ∃ l < a * d, w a d (n + l) = w a d n + k % h a d)).card := by
  classical
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hc⟩
    obtain ⟨n, rfl⟩ := hc.1
    rw [← Nat.mod_add_div n (a * d)] at hc
    exact ⟨n % (a * d), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hd)), (normalized ha hd _ _ k).mp hc⟩⟩
  · rintro ⟨r, hr⟩
    have hr' := (Finset.mem_filter.mp hr).2
    exact ⟨w a d r, by simpa using (normalized ha hd r 0 k).mpr hr'⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro a d ha hd hc k _
  change ((∃ x, ShiftCollision.collides a d k x) ↔
      ∃ l u v : ℕ, l < a * d ∧ u < 2 ∧ v < 2 ∧
        k % ShiftCollision.h a d = ShiftCollision.w a d l + a * u + (a + d) * v ∧
        0 < ShiftCollision.weight a l u ∧ 0 < ShiftCollision.weight d l v) ∧
    (∀ j : ℕ, ((Finset.Ico (j * ShiftCollision.h a d) ((j + 1) * ShiftCollision.h a d)).filter
        (ShiftCollision.collides a d k)).card =
      ∑ l ∈ Finset.range (a * d), ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2,
        if k % ShiftCollision.h a d = ShiftCollision.w a d l + a * u + (a + d) * v then
          ShiftCollision.weight a l u * ShiftCollision.weight d l v else 0)
  constructor
  · rw [ShiftCollision.exists_collision ha hd, ShiftCollision.card_offsets ha hd hc]
    simp only [Finset.sum_pos_iff, Finset.mem_range]
    constructor
    · rintro ⟨l, hl, u, hu, v, hv, hp⟩
      split_ifs at hp with ht
      · exact ⟨l, u, v, hl, hu, hv, ht, (pos_iff_ne_zero.mpr fun he => by simp [he] at hp),
          (pos_iff_ne_zero.mpr fun he => by simp [he] at hp)⟩
      · omega
    · rintro ⟨l, u, v, hl, hu, hv, ht, hwa, hwd⟩
      exact ⟨l, hl, u, hu, v, hv, by simpa [ht] using Nat.mul_pos hwa hwd⟩
  · intro j
    rw [ShiftCollision.card_period ha hd, ShiftCollision.card_offsets ha hd hc]
