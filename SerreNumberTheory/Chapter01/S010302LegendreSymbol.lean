import SerreNumberTheory.Chapter01.S010301Squares

namespace SerreNumberTheory

/-!
# 平方剰余の相互法則：Legendre 記号（S1.3.2）

Legendre 記号を整数値として定義し，素体での半指数乗と対応させる．
定理5(iii) は Serre の証明に従い，代数閉体の原始8乗根を用いる．
Mathlib の Legendre 記号や平方剰余の補充法則は使用しない．
-/

/-! ## 指数と合同式に関する準備 -/

/-- ε(n) = ((n-1)/2) mod 2．奇数 n に対して用いる． -/
def serreEpsilon (n : ℕ) : ℕ := ((n - 1) / 2) % 2

/-- ω(n) = ((n²-1)/8) mod 2．奇数 n に対して用いる． -/
def serreOmega (n : ℕ) : ℕ := ((n ^ 2 - 1) / 8) % 2

/-- 奇数 n の ε(n) は n mod 4 で決まる． -/
theorem serreEpsilon_eq_if (n : ℕ) (hn : Odd n) :
    serreEpsilon n = if n % 4 = 1 then 0 else 1 := by
  obtain ⟨k, hk⟩ := hn
  unfold serreEpsilon
  by_cases h : n % 4 = 1
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

/-- 奇数の 8 による剰余は 1, 3, 5, 7 のいずれかである． -/
theorem serre_odd_mod_eight (n : ℕ) (hn : Odd n) :
    n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
  obtain ⟨k, hk⟩ := hn
  omega

/-- 奇数 n の ω(n) は n mod 8 で決まる． -/
theorem serreOmega_eq_if (n : ℕ) (hn : Odd n) :
    serreOmega n = if n % 8 = 1 ∨ n % 8 = 7 then 0 else 1 := by
  let k := n / 8
  let r := n % 8
  have hnr : n = 8 * k + r := by
    dsimp [k, r]
    omega
  -- n² = 16(4k²+kr)+r²．16 の倍数は ω の値に影響しない．
  have hsquare : n ^ 2 = 16 * (4 * k ^ 2 + k * r) + r ^ 2 := by
    rw [hnr]
    ring
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    exact serre_odd_mod_eight n hn
  unfold serreOmega
  change ((n ^ 2 - 1) / 8) % 2 = if r = 1 ∨ r = 7 then 0 else 1
  rcases hr with hr | hr | hr | hr
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega

/-! ### 負の奇数も含む整数版 -/

/-- 整数 n に対する ε(n)．値は 0 または 1． -/
def serreEpsilonInt (n : ℤ) : ℤ := ((n - 1) / 2) % 2

/-- 整数 n に対する ω(n)．値は 0 または 1． -/
def serreOmegaInt (n : ℤ) : ℤ := ((n ^ 2 - 1) / 8) % 2

/-- 負の奇数も含めて ε(n) の剰余による表示が成立する． -/
theorem serreEpsilonInt_eq_if (n : ℤ) (hn : Odd n) :
    serreEpsilonInt n = if n % 4 = 1 then 0 else 1 := by
  obtain ⟨k, hk⟩ := hn
  unfold serreEpsilonInt
  by_cases h : n % 4 = 1
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

/-- 負の奇数も含めて ω(n) の剰余による表示が成立する． -/
theorem serreOmegaInt_eq_if (n : ℤ) (hn : Odd n) :
    serreOmegaInt n = if n % 8 = 1 ∨ n % 8 = 7 then 0 else 1 := by
  let k := n / 8
  let r := n % 8
  have hnr : n = 8 * k + r := by
    dsimp [k, r]
    omega
  have hsquare : n ^ 2 = 16 * (4 * k ^ 2 + k * r) + r ^ 2 := by
    rw [hnr]
    ring
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨l, hl⟩ := hn
    dsimp [r]
    omega
  unfold serreOmegaInt
  change ((n ^ 2 - 1) / 8) % 2 = if r = 1 ∨ r = 7 then 0 else 1
  rcases hr with hr | hr | hr | hr
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega
  · rw [hr] at hsquare ⊢
    norm_num at hsquare ⊢ <;> omega

/-- a^d=1 ならば a^m は m の d による剰余だけで決まる． -/
theorem serre_pow_eq_pow_mod {M : Type*} [Monoid M]
    (a : M) (d m : ℕ) (h : a ^ d = 1) : a ^ m = a ^ (m % d) := by
  have hm : m % d + d * (m / d) = m := by
    exact Nat.mod_add_div m d
  calc
    a ^ m = a ^ (m % d + d * (m / d)) := by
      exact congrArg (fun t : ℕ => a ^ t) hm.symm
    _ = a ^ (m % d) * a ^ (d * (m / d)) := by rw [pow_add]
    _ = a ^ (m % d) * (a ^ d) ^ (m / d) := by rw [pow_mul]
    _ = a ^ (m % d) := by rw [h, one_pow, mul_one]

/-- (-1)^m は m の偶奇だけで決まる． -/
theorem serre_neg_one_pow_mod_two {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ m = (-1 : R) ^ (m % 2) := by
  exact serre_pow_eq_pow_mod (-1 : R) 2 m neg_one_sq

/-! ## ε と ω の準同型性（教科書の括弧内） -/

/-- 積が奇数なら左の因子も奇数である． -/
theorem serre_odd_of_mul_mod_two (a b : ℕ) (h : (a * b) % 2 = 1) : Odd a := by
  apply Nat.odd_iff.mpr
  by_contra hne
  have ha : a % 2 = 0 := by omega
  have hm := Nat.mul_mod a b 2
  rw [ha, zero_mul, Nat.zero_mod] at hm
  omega

/-- 偶数 m=4 に対する単元の代表元は 1 または 3． -/
theorem serre_unit_val_four (x : (ZMod 4)ˣ) :
    (x : ZMod 4).val = 1 ∨ (x : ZMod 4).val = 3 := by
  have hprod : (x : ZMod 4) * (↑(x⁻¹) : ZMod 4) = 1 := by
    exact congrArg (fun z : (ZMod 4)ˣ => (z : ZMod 4)) (mul_inv_cancel x)
  have hm := congrArg (fun z : ZMod 4 => z.val) hprod
  rw [ZMod.val_mul, ZMod.val_one_eq_one_mod] at hm
  have hm2 : ((x : ZMod 4).val * (↑(x⁻¹) : ZMod 4).val) % 2 = 1 := by omega
  have ho := serre_odd_of_mul_mod_two _ _ hm2
  have hodd := Nat.odd_iff.mp ho
  have hlt : (x : ZMod 4).val < 4 := ZMod.val_lt _
  omega

/-- 偶数 m=8 に対する単元の代表元は 1,3,5,7 のいずれか． -/
theorem serre_unit_val_eight (x : (ZMod 8)ˣ) :
    (x : ZMod 8).val = 1 ∨ (x : ZMod 8).val = 3 ∨
      (x : ZMod 8).val = 5 ∨ (x : ZMod 8).val = 7 := by
  have hprod : (x : ZMod 8) * (↑(x⁻¹) : ZMod 8) = 1 := by
    exact congrArg (fun z : (ZMod 8)ˣ => (z : ZMod 8)) (mul_inv_cancel x)
  have hm := congrArg (fun z : ZMod 8 => z.val) hprod
  rw [ZMod.val_mul, ZMod.val_one_eq_one_mod] at hm
  have hm2 : ((x : ZMod 8).val * (↑(x⁻¹) : ZMod 8).val) % 2 = 1 := by omega
  have ho := serre_odd_of_mul_mod_two _ _ hm2
  have hodd := Nat.odd_iff.mp ho
  have hlt : (x : ZMod 8).val < 8 := ZMod.val_lt _
  omega

/-- ε : (ℤ/4ℤ)ˣ → ℤ/2ℤ．終域の加法を乗法記法で表す． -/
def serreEpsilonHom : (ZMod 4)ˣ →* Multiplicative (ZMod 2) where
  toFun := fun x => Multiplicative.ofAdd (serreEpsilon (x : ZMod 4).val : ZMod 2)
  map_one' := by
    change (serreEpsilon (1 : ZMod 4).val : ZMod 2) = 0
    rw [ZMod.val_one_eq_one_mod] <;> decide
  map_mul' := by
    intro x y
    change (serreEpsilon ((x : ZMod 4) * (y : ZMod 4)).val : ZMod 2) =
      (serreEpsilon (x : ZMod 4).val : ZMod 2) + (serreEpsilon (y : ZMod 4).val : ZMod 2)
    rw [ZMod.val_mul]
    rcases serre_unit_val_four x with hx | hx <;>
      rcases serre_unit_val_four y with hy | hy <;> rw [hx, hy] <;> decide

/-- ω : (ℤ/8ℤ)ˣ → ℤ/2ℤ．4種類の代表元の積を調べる． -/
def serreOmegaHom : (ZMod 8)ˣ →* Multiplicative (ZMod 2) where
  toFun := fun x => Multiplicative.ofAdd (serreOmega (x : ZMod 8).val : ZMod 2)
  map_one' := by
    change (serreOmega (1 : ZMod 8).val : ZMod 2) = 0
    rw [ZMod.val_one_eq_one_mod] <;> decide
  map_mul' := by
    intro x y
    change (serreOmega ((x : ZMod 8) * (y : ZMod 8)).val : ZMod 2) =
      (serreOmega (x : ZMod 8).val : ZMod 2) + (serreOmega (y : ZMod 8).val : ZMod 2)
    rw [ZMod.val_mul]
    rcases serre_unit_val_eight x with hx | hx | hx | hx <;>
      rcases serre_unit_val_eight y with hy | hy | hy | hy <;> rw [hx, hy] <;> decide

/-! ## Legendre 記号の定義と基本性質 -/

section LegendreSymbol

variable (p : ℕ) [Fact p.Prime]

/-- 素体 F_p における Legendre 記号を整数値として定義する．奇素数に対して用いる． -/
def serreLegendreSymbol (x : ZMod p) : ℤ :=
  if x = 0 then 0 else if x ^ ((p - 1) / 2) = 1 then 1 else -1

/-- 整数 a の Legendre 記号は，a の F_p への標準的な像で定義する． -/
def serreLegendreInt (a : ℤ) : ℤ := serreLegendreSymbol p (a : ZMod p)

/-- Legendre 記号の値は 0, 1, -1 のいずれかである． -/
theorem serreLegendreSymbol_values (x : ZMod p) :
    serreLegendreSymbol p x = 0 ∨ serreLegendreSymbol p x = 1 ∨
      serreLegendreSymbol p x = -1 := by
  unfold serreLegendreSymbol
  by_cases hx : x = 0
  · rw [if_pos hx]
    exact Or.inl rfl
  · rw [if_neg hx]
    by_cases h : x ^ ((p - 1) / 2) = 1
    · rw [if_pos h]
      exact Or.inr (Or.inl rfl)
    · rw [if_neg h]
      exact Or.inr (Or.inr rfl)

/-- (0/p)=0． -/
@[simp]
theorem serreLegendreSymbol_zero : serreLegendreSymbol p 0 = 0 := by
  unfold serreLegendreSymbol
  rw [if_pos rfl]

/-- 奇素数 p について半指数 d=(p-1)/2 は正である． -/
theorem serre_half_prime_pos (hp2 : p ≠ 2) : 0 < (p - 1) / 2 := by
  have hp : Nat.Prime p := Fact.out
  have hle : 2 ≤ p := hp.two_le
  omega

/-- 奇素数 p について 2 は F_p で非零である． -/
theorem serre_two_ne_zero (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hc : ((2 : ℕ) : ZMod p) = 0 := by exact h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hc
  have hp : Nat.Prime p := Fact.out
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
  exact hp2 (le_antisymm hle hp.two_le)

/-- 整数値の Legendre 記号を F_p に移すと半指数乗に一致する． -/
theorem serreLegendreSymbol_cast (hp2 : p ≠ 2) (x : ZMod p) :
    (serreLegendreSymbol p x : ZMod p) = x ^ ((p - 1) / 2) := by
  by_cases hx : x = 0
  · simp only [hx, serreLegendreSymbol_zero, Int.cast_zero,
      zero_pow (Nat.ne_of_gt (serre_half_prime_pos p hp2))]
  · have hsign : x ^ ((p - 1) / 2) = 1 ∨ x ^ ((p - 1) / 2) = -1 := by
      have h := finiteField_halfPower_eq_one_or_neg_one (ZMod p) p hp2 x hx
      rw [ZMod.card] at h
      exact h
    unfold serreLegendreSymbol
    rw [if_neg hx]
    by_cases h : x ^ ((p - 1) / 2) = 1
    · -- 条件式を先に確定させ，その後で半指数乗を 1 に置き換える．
      rw [if_pos h]
      calc
        ((1 : ℤ) : ZMod p) = 1 := by norm_num
        _ = x ^ ((p - 1) / 2) := by exact h.symm
    · rw [if_neg h]
      have hn : x ^ ((p - 1) / 2) = -1 := hsign.resolve_left h
      simp only [hn, Int.cast_neg, Int.cast_one]

/-- 0, 1, -1 に限れば，F_p への整数の写像は単射である（p≠2）． -/
theorem serre_signed_cast_injective (hp2 : p ≠ 2) (a b : ℤ)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hne : (-1 : ZMod p) ≠ 1 := by
    exact finiteField_neg_one_ne_one_of_char_ne_two (ZMod p) p hp2
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [hne, Ne.symm hne] at h ⊢

/-- 0, 1, -1 の積も 0, 1, -1 のいずれかである． -/
theorem serre_signed_mul (a b : ℤ)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    a * b = 0 ∨ a * b = 1 ∨ a * b = -1 := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> norm_num [ha, hb]

/-- Legendre 記号は乗法を保つ． -/
theorem serreLegendreSymbol_mul (hp2 : p ≠ 2) (x y : ZMod p) :
    serreLegendreSymbol p (x * y) = serreLegendreSymbol p x * serreLegendreSymbol p y := by
  apply serre_signed_cast_injective p hp2
  · exact serreLegendreSymbol_values p (x * y)
  · apply serre_signed_mul
    · exact serreLegendreSymbol_values p x
    · exact serreLegendreSymbol_values p y
  · simp only [Int.cast_mul, serreLegendreSymbol_cast p hp2]
    exact mul_pow x y _

/-- 整数についても Legendre 記号は乗法を保つ． -/
theorem serreLegendreInt_mul (hp2 : p ≠ 2) (a b : ℤ) :
    serreLegendreInt p (a * b) = serreLegendreInt p a * serreLegendreInt p b := by
  unfold serreLegendreInt
  rw [Int.cast_mul]
  exact serreLegendreSymbol_mul p hp2 (a : ZMod p) (b : ZMod p)

/-- 非零元の Legendre 記号が1であることと平方数であることは同値． -/
theorem serreLegendreSymbol_eq_one_iff_square (hp2 : p ≠ 2)
    (x : ZMod p) (hx : x ≠ 0) :
    serreLegendreSymbol p x = 1 ↔ ∃ y : ZMod p, y ^ 2 = x := by
  have h := finiteField_square_iff_halfPower_eq_one (ZMod p) p hp2 x hx
  rw [ZMod.card] at h
  unfold serreLegendreSymbol
  rw [if_neg hx]
  by_cases hpow : x ^ ((p - 1) / 2) = 1
  · rw [if_pos hpow]
    constructor
    · intro _
      exact h.mpr hpow
    · intro _
      rfl
  · rw [if_neg hpow]
    constructor
    · intro hn
      norm_num at hn
    · intro hs
      exact (hpow (h.mp hs)).elim

/-- 定理5(i)：(1/p)=1． -/
theorem serreLegendre_one : serreLegendreInt p 1 = 1 := by
  unfold serreLegendreInt serreLegendreSymbol
  rw [Int.cast_one, if_neg one_ne_zero, one_pow, if_pos rfl]

/-- 定理5(ii)：(-1/p)=(-1)^ε(p)． -/
theorem serreLegendre_neg_one (hp2 : p ≠ 2) :
    serreLegendreInt p (-1) = (-1 : ℤ) ^ serreEpsilon p := by
  have he : serreEpsilon p = 0 ∨ serreEpsilon p = 1 := by
    unfold serreEpsilon
    omega
  apply serre_signed_cast_injective p hp2
  · exact serreLegendreSymbol_values p _
  · rcases he with he | he <;> norm_num [he]
  · unfold serreLegendreInt
    simp only [serreLegendreSymbol_cast p hp2, Int.cast_neg, Int.cast_one, Int.cast_pow]
    exact serre_neg_one_pow_mod_two ((p - 1) / 2)

/-! ## 代数閉体と原始8乗根 -/

/-- 代数閉体で α^4=-1 を満たす α を取れば α^8=1 である． -/
theorem serre_eighth_root_pow_eight {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) : a ^ 8 = 1 := by
  calc
    a ^ 8 = (a ^ 4) ^ 2 := by rw [← pow_mul]
    _ = (-1 : L) ^ 2 := by rw [h4]
    _ = 1 := by exact neg_one_sq

/-- 8 の正の約数で 4 を割り切らないものは 8 のみ． -/
theorem serre_dvd_eight_not_dvd_four (d : ℕ) (h8 : d ∣ 8) (h4 : ¬ d ∣ 4) : d = 8 := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos h8 (by decide)
  have hle : d ≤ 8 := Nat.le_of_dvd (by decide) h8
  -- 1 ≤ d ≤ 8 なので，可能な値を列挙する．
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by
    omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd
  · -- 1 は 4 の約数なので矛盾する．
    rw [hd] at h4
    exact (h4 (by decide)).elim
  · -- 2 は 4 の約数なので矛盾する．
    rw [hd] at h4
    exact (h4 (by decide)).elim
  · -- 3 は 8 の約数ではない．
    rw [hd] at h8
    norm_num at h8
  · -- 4 は 4 の約数なので矛盾する．
    rw [hd] at h4
    exact (h4 (by decide)).elim
  · -- 5 は 8 の約数ではない．
    rw [hd] at h8
    norm_num at h8
  · -- 6 は 8 の約数ではない．
    rw [hd] at h8
    norm_num at h8
  · -- 7 は 8 の約数ではない．
    rw [hd] at h8
    norm_num at h8
  · -- 残るのは d = 8 の場合のみ．
    exact hd

/-- 標数が2でない場合，α^4=-1 を満たす元は原始8乗根である． -/
theorem serre_isPrimitiveRoot_eight {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) (hne : (-1 : L) ≠ 1) : IsPrimitiveRoot a 8 := by
  have h8 : a ^ 8 = 1 := serre_eighth_root_pow_eight a h4
  have hd8 : orderOf a ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr h8
  have hd4 : ¬ orderOf a ∣ 4 := by
    intro hd
    have ha4 : a ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact hne (h4.symm.trans ha4)
  have hord : orderOf a = 8 := serre_dvd_eight_not_dvd_four (orderOf a) hd8 hd4
  constructor
  · exact h8
  · intro m hm
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hm

/-- α^4=-1 なら α^7 は α の逆元である． -/
theorem serre_eighth_root_inverse {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) : a ^ 7 = a⁻¹ := by
  have h8 : a ^ 8 = 1 := serre_eighth_root_pow_eight a h4
  have ha : a ≠ 0 := by
    intro h
    rw [h] at h8
    norm_num at h8
  apply mul_right_cancel₀ ha
  calc
    a ^ 7 * a = a ^ 8 := by
      -- pow_succ a 7 : a^(7+1) = a^7 * a．
      exact (pow_succ a 7).symm
    _ = 1 := h8
    _ = a⁻¹ * a := by rw [inv_mul_cancel₀ ha]

/-- α^4=-1 のとき (α+α⁻¹)^2=2．α⁻¹=α^7 として計算する． -/
theorem serre_eighth_root_sum_square {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) : (a + a ^ 7) ^ 2 = 2 := by
  have h8 : a ^ 8 = 1 := serre_eighth_root_pow_eight a h4
  have h6 : a ^ 6 = -(a ^ 2) := by
    calc
      a ^ 6 = a ^ 4 * a ^ 2 := by rw [← pow_add]
      _ = -(a ^ 2) := by rw [h4, neg_one_mul]
  calc
    (a + a ^ 7) ^ 2 = a ^ 2 + 2 * a ^ 8 + a ^ 14 := by ring
    _ = a ^ 2 + 2 * 1 + a ^ (14 % 8) := by
      rw [h8, serre_pow_eq_pow_mod a 8 14 h8]
    _ = a ^ 2 + 2 * 1 + -(a ^ 2) := by
      change a ^ 2 + 2 * 1 + a ^ 6 = _
      rw [h6]
    _ = 2 := by ring

/-- α^4=-1 から，α^5=-α が従う． -/
theorem serre_eighth_root_pow_five {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) : a ^ 5 = -a := by
  rw [pow_succ, h4, neg_one_mul]

/-- α^4=-1 から，α^3=-α^7 が従う． -/
theorem serre_eighth_root_pow_three {L : Type*} [Field L] (a : L)
    (h4 : a ^ 4 = -1) : a ^ 3 = -(a ^ 7) := by
  have h7 : a ^ 7 = -(a ^ 3) := by
    calc
      a ^ 7 = a ^ 4 * a ^ 3 := by rw [← pow_add]
      _ = -(a ^ 3) := by rw [h4, neg_one_mul]
  rw [h7, neg_neg]

/-- y=α+α⁻¹ の p 乗を p mod 8 に応じて計算する． -/
theorem serre_eighth_root_sum_frobenius {L : Type*} [Field L] [CharP L p]
    (hp2 : p ≠ 2) (a : L) (h4 : a ^ 4 = -1) :
    (a + a ^ 7) ^ p =
      if p % 8 = 1 ∨ p % 8 = 7 then a + a ^ 7 else -(a + a ^ 7) := by
  have hp : Nat.Prime p := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h8 : a ^ 8 = 1 := serre_eighth_root_pow_eight a h4
  -- Frobenius 写像の加法性（S010101）．
  have hadd : (a + a ^ 7) ^ p = a ^ p + (a ^ 7) ^ p := by
    exact myFrobeniusFun_add L p a (a ^ 7)
  have hreduce : (a + a ^ 7) ^ p = a ^ (p % 8) + a ^ ((7 * p) % 8) := by
    calc
      (a + a ^ 7) ^ p = a ^ p + (a ^ 7) ^ p := hadd
      _ = a ^ p + a ^ (7 * p) := by rw [pow_mul]
      _ = a ^ (p % 8) + a ^ ((7 * p) % 8) := by
        rw [serre_pow_eq_pow_mod a 8 p h8, serre_pow_eq_pow_mod a 8 (7 * p) h8]
  rw [hreduce]
  rcases serre_odd_mod_eight p hodd with hr | hr | hr | hr
  · have hs : (7 * p) % 8 = 7 := by omega
    rw [hr, hs, if_pos (Or.inl rfl), pow_one]
  · have hs : (7 * p) % 8 = 5 := by omega
    have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    rw [if_neg hnot, hr, hs]
    rw [serre_eighth_root_pow_three a h4, serre_eighth_root_pow_five a h4]
    ring
  · have hs : (7 * p) % 8 = 3 := by omega
    have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    rw [if_neg hnot, hr, hs]
    rw [serre_eighth_root_pow_three a h4, serre_eighth_root_pow_five a h4]
    ring
  · have hs : (7 * p) % 8 = 1 := by omega
    rw [hr, hs, if_pos (Or.inr rfl), pow_one]
    exact add_comm _ _

/-! ## 定理5(iii)：2 の Legendre 記号 -/

/-- 代数閉体で y²=φ(x) なら φ(x^((p-1)/2))=y^(p-1)． -/
theorem serre_halfPower_eq_root_power (hp2 : p ≠ 2)
    {L : Type*} [Field L] (φ : ZMod p →+* L) (x : ZMod p) (y : L)
    (hy : y ^ 2 = φ x) : φ (x ^ ((p - 1) / 2)) = y ^ (p - 1) := by
  have hd : ((p - 1) / 2) * 2 = p - 1 := by
    have h := finiteField_half_card_sub_one_mul_two (ZMod p) p hp2
    rw [ZMod.card] at h
    exact h
  have hd' : 2 * ((p - 1) / 2) = p - 1 := by
    rw [Nat.mul_comm 2]
    exact hd
  calc
    φ (x ^ ((p - 1) / 2)) = (φ x) ^ ((p - 1) / 2) := by exact map_pow φ x _
    _ = (y ^ 2) ^ ((p - 1) / 2) := by rw [hy]
    _ = y ^ (2 * ((p - 1) / 2)) := by rw [pow_mul]
    _ = y ^ (p - 1) := by rw [hd']

/-- x=y² を満たす拡大体の元 y について，Legendre 記号は y^(p-1) に等しい． -/
theorem serreLegendreSymbol_eq_root_power (hp2 : p ≠ 2)
    {L : Type*} [Field L] (φ : ZMod p →+* L) (x : ZMod p) (y : L)
    (hy : y ^ 2 = φ x) : (serreLegendreSymbol p x : L) = y ^ (p - 1) := by
  calc
    (serreLegendreSymbol p x : L) = φ (serreLegendreSymbol p x : ZMod p) := by
      exact (map_intCast φ (serreLegendreSymbol p x)).symm
    _ = φ (x ^ ((p - 1) / 2)) := by rw [serreLegendreSymbol_cast p hp2]
    _ = y ^ (p - 1) := by exact serre_halfPower_eq_root_power p hp2 φ x y hy

/-- 定理5(iii)の核心：2^((p-1)/2) を代数閉体の原始8乗根で計算する． -/
theorem serre_two_halfPower (hp2 : p ≠ 2) :
    (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ serreOmega p := by
  -- Ω = AlgebraicClosure (ZMod p)．
  -- 型クラスの簡約で局所的な型の別名が残らないよう，型を直接書く．
  letI : CharP (AlgebraicClosure (ZMod p)) p := by
    exact AlgebraicClosure.instCharP (ZMod p)
  let φ : ZMod p →+* AlgebraicClosure (ZMod p) := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  -- α^4=-1 を満たす根を取る．標数が2でないので原始8乗根である．
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) (by decide : 0 < (4 : ℕ))
  let y : AlgebraicClosure (ZMod p) := a + a ^ 7
  have hy : y ^ 2 = (2 : AlgebraicClosure (ZMod p)) := by
    exact serre_eighth_root_sum_square a ha
  have hmaptwo : φ (2 : ZMod p) = (2 : AlgebraicClosure (ZMod p)) := by
    exact map_ofNat φ 2
  have hroot : y ^ 2 = φ (2 : ZMod p) := by rw [hmaptwo]; exact hy
  have hyne : y ≠ 0 := by
    intro hz
    rw [hz] at hroot
    have hzero : φ (2 : ZMod p) = φ 0 := by
      calc
        φ (2 : ZMod p) = (0 : AlgebraicClosure (ZMod p)) ^ 2 := hroot.symm
        _ = 0 := by norm_num
        _ = φ 0 := (map_zero φ).symm
    exact serre_two_ne_zero p hp2 (fieldRingHom_injective φ hzero)
  have hp : Nat.Prime p := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hω := serreOmega_eq_if p hodd
  have hyfrobenius : y ^ p = (-1 : AlgebraicClosure (ZMod p)) ^ serreOmega p * y := by
    have h := serre_eighth_root_sum_frobenius p hp2 a ha
    change y ^ p = (if p % 8 = 1 ∨ p % 8 = 7 then y else -y) at h
    rw [h, hω]
    by_cases hr : p % 8 = 1 ∨ p % 8 = 7
    · -- p ≡ ±1 (mod 8) の場合：(-1)^0 * y = y．
      simp only [if_pos hr, pow_zero, one_mul]
    · -- p ≡ ±5 (mod 8) の場合：(-1)^1 * y = -y．
      simp only [if_neg hr, pow_one]
      exact (neg_one_mul y).symm
  -- y≠0 なので y^p=y^(p-1)*y の両辺から y を約分する．
  have hpred : p - 1 + 1 = p := by have := hp.two_le; omega
  have hyPower : y ^ (p - 1) = (-1 : AlgebraicClosure (ZMod p)) ^ serreOmega p := by
    apply mul_right_cancel₀ hyne
    rw [← pow_succ, hpred]
    exact hyfrobenius
  -- 素体への帰還：φ の単射性を用いる．
  apply fieldRingHom_injective φ
  calc
    φ ((2 : ZMod p) ^ ((p - 1) / 2)) = y ^ (p - 1) := by
      exact serre_halfPower_eq_root_power p hp2 φ 2 y hroot
    _ = (-1 : AlgebraicClosure (ZMod p)) ^ serreOmega p := hyPower
    _ = φ ((-1 : ZMod p) ^ serreOmega p) := by rw [map_pow, map_neg, map_one]

/-- 定理5(iii)：(2/p)=(-1)^ω(p)． -/
theorem serreLegendre_two (hp2 : p ≠ 2) :
    serreLegendreInt p 2 = (-1 : ℤ) ^ serreOmega p := by
  have hω : serreOmega p = 0 ∨ serreOmega p = 1 := by
    unfold serreOmega
    omega
  apply serre_signed_cast_injective p hp2
  · exact serreLegendreSymbol_values p _
  · rcases hω with hω | hω <;> norm_num [hω]
  · unfold serreLegendreInt
    simp only [serreLegendreSymbol_cast p hp2, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_two]
    exact serre_two_halfPower p hp2

/-- （S010302 定理5）1, -1, 2 の Legendre 記号の公式． -/
theorem serreLegendre_elementary (hp2 : p ≠ 2) :
    serreLegendreInt p 1 = 1 ∧
      serreLegendreInt p (-1) = (-1 : ℤ) ^ serreEpsilon p ∧
      serreLegendreInt p 2 = (-1 : ℤ) ^ serreOmega p := by
  constructor
  · exact serreLegendre_one p
  · constructor
    · exact serreLegendre_neg_one p hp2
    · exact serreLegendre_two p hp2

/-! ## 定理5の注意：平方剰余としての表現 -/

/-- -1 が p を法とする平方剰余であることと p≡1 (mod 4) は同値． -/
theorem serre_neg_one_square_iff (hp2 : p ≠ 2) :
    (∃ y : ZMod p, y ^ 2 = -1) ↔ p % 4 = 1 := by
  rw [← serreLegendreSymbol_eq_one_iff_square p hp2 (-1) (neg_ne_zero.mpr one_ne_zero)]
  have h : serreLegendreSymbol p (-1) = (-1 : ℤ) ^ serreEpsilon p := by
    have h' := serreLegendre_neg_one p hp2
    unfold serreLegendreInt at h'
    rw [Int.cast_neg, Int.cast_one] at h'
    exact h'
  have hp : Nat.Prime p := Fact.out
  rw [h, serreEpsilon_eq_if p (hp.odd_of_ne_two hp2)]
  by_cases hr : p % 4 = 1
  · rw [if_pos hr] <;> simp [hr]
  · rw [if_neg hr] <;> norm_num [hr]

/-- 2 が p を法とする平方剰余であることと p≡±1 (mod 8) は同値． -/
theorem serre_two_square_iff (hp2 : p ≠ 2) :
    (∃ y : ZMod p, y ^ 2 = 2) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  rw [← serreLegendreSymbol_eq_one_iff_square p hp2 2 (serre_two_ne_zero p hp2)]
  have h : serreLegendreSymbol p 2 = (-1 : ℤ) ^ serreOmega p := by
    simpa only [serreLegendreInt, Int.cast_two] using serreLegendre_two p hp2
  have hp : Nat.Prime p := Fact.out
  rw [h, serreOmega_eq_if p (hp.odd_of_ne_two hp2)]
  by_cases hr : p % 8 = 1 ∨ p % 8 = 7
  · rw [if_pos hr] <;> simp [hr]
  · rw [if_neg hr] <;> norm_num [hr]

end LegendreSymbol

end SerreNumberTheory
