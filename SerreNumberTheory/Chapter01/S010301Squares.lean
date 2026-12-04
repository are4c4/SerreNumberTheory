import SerreNumberTheory.Chapter01.S010202ChevalleyWarning

namespace SerreNumberTheory

/-!
# 平方剰余の相互法則：有限体の平方数（S1.3.1）

K を位数 q の有限体とする．
定理4(a) は Frobenius 写像の単射性と有限性から示す．
定理4(b) は Serre に従い，代数閉体に平方根を取り，
前節までに証明した固定部分体と乗法群の巡回性を用いる．
Mathlib の Euler の規準や二次指標の完成済みの定理は使わない．
-/

section Squares

variable (K : Type*) [Field K] [Fintype K]

/-! ## 定理4(a)：標数2の場合 -/

/--
（S010301 定理4(a)）標数2の有限体の任意の元は平方数である．
-/
theorem finiteField_every_element_square_char_two [CharP K 2] (x : K) :
    ∃ y : K, y ^ 2 = x := by
  -- 2 は素数なので，以前に定義した Frobenius 写像を使える．
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

  -- Frobenius 写像は単射である（S010101）．
  have hinj : Function.Injective (myFrobenius K 2) := by
    exact myFrobenius_injective K 2

  -- 有限集合からそれ自身への単射は全射である．
  have hsurj : Function.Surjective (myFrobenius K 2) := by
    exact Finite.surjective_of_injective hinj

  -- 全射性により，Frobenius で x に移る元 y が存在する．
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨y, ?_⟩
  rw [myFrobenius_apply] at hy
  exact hy

/-! ## 標数が奇数の場合の準備 -/

section OddCharacteristic

variable (p : ℕ) [CharP K p]

/--
標数 p が2でなければ，有限体の位数 q は奇数である．
-/
theorem finiteField_card_odd_of_char_ne_two (hp2 : p ≠ 2) :
    Odd (Fintype.card K) := by
  have hp : Nat.Prime p := by
    exact finiteField_char_is_prime K p
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let f := Module.finrank (ZMod p) K

  -- q = p^f（S010101 定理1）．
  have hcard : Fintype.card K = p ^ f := by
    exact finiteField_card_eq_pow_finrank K p

  -- 2 以外の素数は奇数である．
  have hpodd : Odd p := by
    exact hp.odd_of_ne_two hp2

  -- 奇数の自然数乗も奇数である．
  rw [hcard]
  exact hpodd.pow

/--
標数が奇数の有限体では，q - 1 は偶数である．
特に ((q - 1) / 2) * 2 = q - 1 が成立する．
-/
theorem finiteField_half_card_sub_one_mul_two (hp2 : p ≠ 2) :
    ((Fintype.card K - 1) / 2) * 2 = Fintype.card K - 1 := by
  have hodd : Odd (Fintype.card K) := by
    exact finiteField_card_odd_of_char_ne_two K p hp2
  -- q = 2*k + 1 と表す．
  obtain ⟨k, hk⟩ := hodd
  -- 自然数の引き算と2による割り算の計算．
  omega

/--
標数が2でない有限体では -1 と 1 は異なる．
-/
theorem finiteField_neg_one_ne_one_of_char_ne_two (hp2 : p ≠ 2) :
    (-1 : K) ≠ 1 := by
  intro h
  -- -1 = 1 と仮定すると，2 = 0 になる．
  have htwo : ((2 : ℕ) : K) = 0 := by
    calc
      ((2 : ℕ) : K) = (1 : K) + 1 := by norm_num
      _ = (-1 : K) + 1 := by rw [h]
      _ = 0 := by exact neg_add_cancel 1
  -- 標数の定義により p は2を割り切る．
  have hdvd : p ∣ 2 := by
    exact (CharP.cast_eq_zero_iff K p 2).mp htwo
  have hp : Nat.Prime p := by
    exact finiteField_char_is_prime K p
  have hle : p ≤ 2 := by
    exact Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
  have hge : 2 ≤ p := by
    exact hp.two_le
  have heq : p = 2 := by
    exact le_antisymm hle hge
  exact hp2 heq

/-! ## 代数閉体を用いた平方数の判定 -/

/--
標数が2でない有限体の非零元 x に対して，
x^((q-1)/2) は 1 または -1 に等しい．
-/
theorem finiteField_halfPower_eq_one_or_neg_one (hp2 : p ≠ 2)
    (x : K) (hx : x ≠ 0) :
    x ^ ((Fintype.card K - 1) / 2) = 1 ∨
      x ^ ((Fintype.card K - 1) / 2) = -1 := by
  have hdouble : ((Fintype.card K - 1) / 2) * 2 = Fintype.card K - 1 := by
    exact finiteField_half_card_sub_one_mul_two K p hp2
  have hxpow : x ^ (Fintype.card K - 1) = 1 := by
    exact finiteField_pow_eq_one_of_card_sub_one_dvd K
      (Fintype.card K - 1) x hx dvd_rfl
  have hsquare : (x ^ ((Fintype.card K - 1) / 2)) ^ 2 = 1 := by
    calc
      (x ^ ((Fintype.card K - 1) / 2)) ^ 2 =
          x ^ (((Fintype.card K - 1) / 2) * 2) := by
        rw [pow_mul]
      _ = x ^ (Fintype.card K - 1) := by rw [hdouble]
      _ = 1 := by exact hxpow
  -- 体では z^2 = 1 ならば z = 1 または z = -1．
  exact sq_eq_one_iff.mp hsquare

/--
標数が2でない有限体において，非零元 x が平方数であることと
x^((q-1)/2) = 1 であることは同値である．
逆向きは Serre の証明と同様に，代数閉体に平方根を取って示す．
-/
theorem finiteField_square_iff_halfPower_eq_one (hp2 : p ≠ 2)
    (x : K) (hx : x ≠ 0) :
    (∃ y : K, y ^ 2 = x) ↔ x ^ ((Fintype.card K - 1) / 2) = 1 := by
  let d := (Fintype.card K - 1) / 2
  have hdouble : d * 2 = Fintype.card K - 1 := by
    exact finiteField_half_card_sub_one_mul_two K p hp2
  have hdouble' : 2 * d = Fintype.card K - 1 := by
    rw [Nat.mul_comm 2 d]
    exact hdouble
  change (∃ y : K, y ^ 2 = x) ↔ x ^ d = 1
  constructor
  · -- 【⇒】x = y^2 と書けるなら x^d = y^(q-1) = 1．
    intro hs
    obtain ⟨y, hy⟩ := hs
    have hyne : y ≠ 0 := by
      intro h
      rw [h] at hy
      have hxzero : x = 0 := by
        simpa using hy.symm
      exact hx hxzero
    calc
      x ^ d = (y ^ 2) ^ d := by rw [hy]
      _ = y ^ (2 * d) := by rw [pow_mul]
      _ = y ^ (Fintype.card K - 1) := by rw [hdouble']
      _ = 1 := by
        exact finiteField_pow_eq_one_of_card_sub_one_dvd K
          (Fintype.card K - 1) y hyne dvd_rfl

  · -- 【⇐】代数閉体内で平方根 y を取り，y が K に属することを示す．
    intro hxpow
    have hp : Nat.Prime p := by
      exact finiteField_char_is_prime K p
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) K := ZMod.algebra K p
    let f := Module.finrank (ZMod p) K
    have hcard : Fintype.card K = p ^ f := by
      exact finiteField_card_eq_pow_finrank K p
    have hf : f ≠ 0 := by
      exact finiteField_pow_exponent_ne_zero K p f hcard

    -- K 自身の代数閉包 Ω を取る．
    let Ω := AlgebraicClosure K

    -- Ω の標数も p である．
    letI : CharP Ω p := by
      change CharP (AlgebraicClosure K) p
      exact AlgebraicClosure.instCharP K

    -- K からその代数閉包への標準的な埋め込み．
    let φ : K →+* Ω := algebraMap K (AlgebraicClosure K)

    -- K と φ の像の間には全単射が存在する．
    let e : K ≃ φ.fieldRange :=
      φ.rangeRestrictFieldEquiv.toEquiv

    -- φ の像は有限集合である．
    letI : Fintype φ.fieldRange :=
      Fintype.ofEquiv K e

    -- φ の像の位数は K の位数と等しい．
    have hImageCard : Fintype.card φ.fieldRange = p ^ f := by
      calc
        Fintype.card φ.fieldRange = Fintype.card K := by
          exact Fintype.card_congr e.symm
        _ = p ^ f := by
          exact hcard

    -- S010101 の定理より，
    -- 位数 p^f の部分体は Frobenius 固定部分体と一致する．
    have hImage : φ.fieldRange = frobeniusFixedSubfield Ω p f := by
      exact subfield_eq_frobeniusFixedSubfield Ω p f
        φ.fieldRange hf hImageCard

    -- Ω は代数閉体なので，y^2 = φ(x) を満たす元 y が存在する．
    have hroot : ∃ y : Ω, y ^ (2 : ℕ) = φ x := by
      exact IsAlgClosed.exists_pow_nat_eq (φ x) (by decide : 0 < (2 : ℕ))
    obtain ⟨y, hy⟩ := hroot

    -- x^d = 1 を Ω に移す．
    have hφx : (φ x) ^ d = 1 := by
      calc
        (φ x) ^ d = φ (x ^ d) := by
          exact (map_pow φ x d).symm
        _ = φ 1 := by rw [hxpow]
        _ = 1 := by exact map_one φ

    -- y^(q-1) = (y^2)^d = φ(x)^d = 1．
    have hyq : y ^ (Fintype.card K - 1) = 1 := by
      calc
        y ^ (Fintype.card K - 1) = y ^ (2 * d) := by rw [hdouble']
        _ = (y ^ 2) ^ d := by rw [pow_mul]
        _ = (φ x) ^ d := by rw [hy]
        _ = 1 := by exact hφx

    -- y^q = y^(q-1)*y = y．
    have hqpos : 0 < Fintype.card K := by exact Fintype.card_pos
    have hqadd : Fintype.card K - 1 + 1 = Fintype.card K := by omega
    have hyfixed : y ^ (p ^ f) = y := by
      calc
        y ^ (p ^ f) = y ^ Fintype.card K := by rw [hcard]
        _ = y ^ (Fintype.card K - 1 + 1) := by rw [hqadd]
        _ = y ^ (Fintype.card K - 1) * y := by rw [pow_succ]
        _ = 1 * y := by rw [hyq]
        _ = y := by exact one_mul y

    -- y は Frobenius 固定部分体，すなわち K の像に属する．
    have hymem : y ∈ frobeniusFixedSubfield Ω p f := by
      exact (mem_frobeniusFixedSubfield_iff Ω p f y).mpr hyfixed
    have hyrange : y ∈ φ.fieldRange := by
      rw [hImage]
      exact hymem

    -- K の元 z で φ(z) = y となるものを取り出す．
    obtain ⟨z, hz⟩ := hyrange
    change φ z = y at hz
    refine ⟨z, ?_⟩
    -- φ は単射なので φ(z^2) = φ(x) から z^2 = x が従う．
    apply fieldRingHom_injective φ
    calc
      φ (z ^ 2) = (φ z) ^ 2 := by exact map_pow φ z 2
      _ = y ^ 2 := by rw [hz]
      _ = φ x := by exact hy

end OddCharacteristic

/-! ## 乗法群の平方数部分群と符号部分群 -/

/--
乗法群 Kˣ 上の d 乗写像を群準同型として定義する．
Kˣ が可換群なので乗法を保つ．
-/
def squareSectionPowerHom (d : ℕ) : Kˣ →* Kˣ where
  toFun := fun x => x ^ d
  map_one' := by exact one_pow d
  map_mul' := by
    intro x y
    exact mul_pow x y d

/-- 非零平方数全体を，2乗準同型の像として定義する． -/
def squareSubgroup : Subgroup Kˣ :=
  (squareSectionPowerHom K 2).range

/-- 平方数部分群の所属条件を，平方根の存在によって表す． -/
@[simp]
theorem mem_squareSubgroup (x : Kˣ) :
    x ∈ squareSubgroup K ↔ ∃ y : Kˣ, y ^ 2 = x := by
  rfl

/-- x^2 = 1 を満たす単元全体を，2乗準同型の核として定義する． -/
def signSubgroup : Subgroup Kˣ :=
  (squareSectionPowerHom K 2).ker

/-- 符号部分群の所属条件は x^2 = 1 である． -/
@[simp]
theorem mem_signSubgroup (x : Kˣ) :
    x ∈ signSubgroup K ↔ x ^ 2 = 1 := by
  rfl

/-- 非零元 -1 を Kˣ の元として定義する． -/
def negativeOneUnit : Kˣ :=
  Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)

/-- 符号部分群に属する元は，ちょうど 1 と -1 である． -/
theorem mem_signSubgroup_iff (x : Kˣ) :
    x ∈ signSubgroup K ↔ x = 1 ∨ x = negativeOneUnit K := by
  rw [mem_signSubgroup]
  constructor
  · intro hx
    have hval : (x : K) ^ 2 = 1 := by
      have h : ((x ^ 2 : Kˣ) : K) = ((1 : Kˣ) : K) := by
        exact congrArg (fun a : Kˣ => (a : K)) hx
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h
      exact h
    rcases sq_eq_one_iff.mp hval with h | h
    · left
      apply Units.val_injective
      change (x : K) = 1
      exact h
    · right
      apply Units.val_injective
      change (x : K) = -1
      exact h
  · intro hx
    rcases hx with hx | hx
    · rw [hx]
      exact one_pow 2
    · rw [hx]
      apply Units.val_injective
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      change (-1 : K) ^ 2 = 1
      exact neg_one_sq

section QuadraticCharacter

variable (p : ℕ) [CharP K p]

/-- 標数が2でなければ，単元 -1 は単元 1 と異なる． -/
theorem negativeOneUnit_ne_one (hp2 : p ≠ 2) : negativeOneUnit K ≠ 1 := by
  intro h
  have hval : (-1 : K) = 1 := by
    exact congrArg (fun a : Kˣ => (a : K)) h
  exact finiteField_neg_one_ne_one_of_char_ne_two K p hp2 hval

/-- 符号部分群 {±1} は標数が2でなければ2個の元を持つ． -/
theorem signSubgroup_card (hp2 : p ≠ 2) : Nat.card (signSubgroup K) = 2 := by
  classical
  have hne : negativeOneUnit K ≠ 1 := by
    exact negativeOneUnit_ne_one K p hp2
  let minus : signSubgroup K := ⟨negativeOneUnit K,
    (mem_signSubgroup_iff K (negativeOneUnit K)).mpr (Or.inr rfl)⟩
  -- Bool の false を 1，true を -1 に対応させる．
  let e : Bool → signSubgroup K := fun b => if b then minus else 1
  have hinj : Function.Injective e := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · change (1 : signSubgroup K) = minus at hab
      have heq : (1 : Kˣ) = negativeOneUnit K := by
        exact congrArg (fun z : signSubgroup K => (z : Kˣ)) hab
      exact (hne heq.symm).elim
    · change minus = (1 : signSubgroup K) at hab
      have heq : negativeOneUnit K = (1 : Kˣ) := by
        exact congrArg (fun z : signSubgroup K => (z : Kˣ)) hab
      exact (hne heq).elim
    · rfl
  have hsurj : Function.Surjective e := by
    intro z
    have hz : (z : Kˣ) = 1 ∨ (z : Kˣ) = negativeOneUnit K := by
      exact (mem_signSubgroup_iff K (z : Kˣ)).mp z.property
    rcases hz with hz | hz
    · refine ⟨false, ?_⟩
      apply Subtype.ext
      change (1 : Kˣ) = (z : Kˣ)
      exact hz.symm
    · refine ⟨true, ?_⟩
      apply Subtype.ext
      change negativeOneUnit K = (z : Kˣ)
      exact hz.symm
  have hbij : Function.Bijective e := by
    exact ⟨hinj, hsurj⟩
  calc
    Nat.card (signSubgroup K) = Nat.card Bool := by
      exact Nat.card_congr (Equiv.ofBijective e hbij).symm
    _ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide

/-- 半指数乗した単元は符号部分群に属する． -/
theorem halfPower_mem_signSubgroup (hp2 : p ≠ 2) (x : Kˣ) :
    x ^ ((Fintype.card K - 1) / 2) ∈ signSubgroup K := by
  rw [mem_signSubgroup]
  rw [← pow_mul, finiteField_half_card_sub_one_mul_two K p hp2]
  apply Units.val_injective
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact finiteField_pow_eq_one_of_card_sub_one_dvd K
    (Fintype.card K - 1) (x : K) (Units.ne_zero x) dvd_rfl

/--
教科書の群準同型 χ : Kˣ → {±1} を x ↦ x^((q-1)/2) として定義する．
-/
def finiteFieldQuadraticCharacter (hp2 : p ≠ 2) : Kˣ →* signSubgroup K where
  toFun := fun x => ⟨x ^ ((Fintype.card K - 1) / 2),
    halfPower_mem_signSubgroup K p hp2 x⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Kˣ) ^ ((Fintype.card K - 1) / 2) = 1
    exact one_pow _
  map_mul' := by
    intro x y
    apply Subtype.ext
    change (x * y) ^ ((Fintype.card K - 1) / 2) =
      x ^ ((Fintype.card K - 1) / 2) * y ^ ((Fintype.card K - 1) / 2)
    exact mul_pow x y _

/-- 二次指標の値を Kˣ の元として取り出すと，半指数乗に等しい． -/
@[simp]
theorem finiteFieldQuadraticCharacter_apply (hp2 : p ≠ 2) (x : Kˣ) :
    (finiteFieldQuadraticCharacter K p hp2 x : Kˣ) =
      x ^ ((Fintype.card K - 1) / 2) := by
  rfl

/-- 単元の平方根の存在は，体の中での平方根の存在と同値である． -/
theorem mem_squareSubgroup_iff_exists_field_square (x : Kˣ) :
    x ∈ squareSubgroup K ↔ ∃ y : K, y ^ 2 = (x : K) := by
  rw [mem_squareSubgroup]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨(y : K), ?_⟩
    have h : ((y ^ 2 : Kˣ) : K) = (x : K) := by
      exact congrArg (fun a : Kˣ => (a : K)) hy
    rw [Units.val_pow_eq_pow_val] at h
    exact h
  · intro hx
    obtain ⟨y, hy⟩ := hx
    have hyne : y ≠ 0 := by
      intro h
      rw [h] at hy
      have hzero : (x : K) = 0 := by simpa using hy.symm
      exact Units.ne_zero x hzero
    let z : Kˣ := Units.mk0 y hyne
    refine ⟨z, ?_⟩
    apply Units.val_injective
    rw [Units.val_pow_eq_pow_val]
    change y ^ 2 = (x : K)
    exact hy

/-- 非零平方数の部分群は二次指標の核に等しい． -/
theorem squareSubgroup_eq_quadraticCharacter_ker (hp2 : p ≠ 2) :
    squareSubgroup K = (finiteFieldQuadraticCharacter K p hp2).ker := by
  ext x
  rw [mem_squareSubgroup_iff_exists_field_square, MonoidHom.mem_ker]
  constructor
  · intro hx
    have hxpow : (x : K) ^ ((Fintype.card K - 1) / 2) = 1 := by
      exact (finiteField_square_iff_halfPower_eq_one K p hp2
        (x : K) (Units.ne_zero x)).mp hx
    apply Subtype.ext
    rw [finiteFieldQuadraticCharacter_apply]
    -- 部分群の単位元を Kˣ の単位元として明示する．
    change x ^ ((Fintype.card K - 1) / 2) = (1 : Kˣ)
    apply Units.val_injective
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hxpow
  · intro hx
    have hu : x ^ ((Fintype.card K - 1) / 2) = 1 := by
      exact congrArg (fun z : signSubgroup K => (z : Kˣ)) hx
    have hv := congrArg (fun z : Kˣ => (z : K)) hu
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
    exact (finiteField_square_iff_halfPower_eq_one K p hp2
      (x : K) (Units.ne_zero x)).mpr hv

/-- 半指数 d = (q-1)/2 は q-1 の倍数ではない． -/
theorem half_card_sub_one_not_dvd (hp2 : p ≠ 2) :
    ¬ (Fintype.card K - 1) ∣ ((Fintype.card K - 1) / 2) := by
  have hpos : 0 < Fintype.card K - 1 := by exact cw_card_sub_one_pos K
  have hdouble : ((Fintype.card K - 1) / 2) * 2 = Fintype.card K - 1 := by
    exact finiteField_half_card_sub_one_mul_two K p hp2
  have hdpos : 0 < (Fintype.card K - 1) / 2 := by omega
  have hdlt : (Fintype.card K - 1) / 2 < Fintype.card K - 1 := by omega
  intro hdvd
  have hle : Fintype.card K - 1 ≤ (Fintype.card K - 1) / 2 := by
    exact Nat.le_of_dvd hdpos hdvd
  exact (not_le_of_gt hdlt) hle

/--
二次指標は全射である．前節の巡回性に基づく存在定理を使い，
指標が 1 でない元を取れば，その指標は -1 となる．
-/
theorem finiteFieldQuadraticCharacter_surjective (hp2 : p ≠ 2) :
    Function.Surjective (finiteFieldQuadraticCharacter K p hp2) := by
  have hdvd : ¬ (Fintype.card K - 1) ∣ ((Fintype.card K - 1) / 2) := by
    exact half_card_sub_one_not_dvd K p hp2
  obtain ⟨y, hy, hypow⟩ := finiteField_exists_nonzero_pow_ne_one K
    ((Fintype.card K - 1) / 2) hdvd
  let a : Kˣ := Units.mk0 y hy
  -- a の指標は -1 である．
  have ha : (finiteFieldQuadraticCharacter K p hp2 a : Kˣ) = negativeOneUnit K := by
    have hs := (finiteFieldQuadraticCharacter K p hp2 a).property
    rcases (mem_signSubgroup_iff K _).mp hs with h | h
    · have hh : a ^ ((Fintype.card K - 1) / 2) = 1 := by
        exact h
      have hv := congrArg (fun z : Kˣ => (z : K)) hh
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
      change y ^ ((Fintype.card K - 1) / 2) = 1 at hv
      exact (hypow hv).elim
    · exact h
  -- 任意の符号は 1 か -1 なので，それぞれ 1 と a を原像に取る．
  intro z
  rcases (mem_signSubgroup_iff K (z : Kˣ)).mp z.property with hz | hz
  · refine ⟨1, ?_⟩
    rw [map_one]
    apply Subtype.ext
    change (1 : Kˣ) = (z : Kˣ)
    exact hz.symm
  · refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha.trans hz.symm

/-- 非零平方数の部分群は乗法群 Kˣ の指数2の部分群である． -/
theorem squareSubgroup_index (hp2 : p ≠ 2) : (squareSubgroup K).index = 2 := by
  let χ := finiteFieldQuadraticCharacter K p hp2
  have hsurj : Function.Surjective χ := by
    exact finiteFieldQuadraticCharacter_surjective K p hp2
  -- 第一同型定理：核の指数は準同型の像の位数に等しい．
  -- χ は全射なので，像から符号部分群への包含写像は全単射．
  let i : χ.range → signSubgroup K := fun z => z.val
  have hi_inj : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact h
  have hi_surj : Function.Surjective i := by
    intro z
    obtain ⟨x, hx⟩ := hsurj z
    have hz : z ∈ χ.range := by
      exact ⟨x, hx⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    rfl
  have hi_bij : Function.Bijective i := by
    constructor
    · exact hi_inj
    · exact hi_surj
  have hcard : Nat.card χ.range = Nat.card (signSubgroup K) := by
    exact Nat.card_congr (Equiv.ofBijective i hi_bij)
  calc
    (squareSubgroup K).index = χ.ker.index := by
      rw [squareSubgroup_eq_quadraticCharacter_ker K p hp2]
    _ = Nat.card χ.range := by exact Subgroup.index_ker χ
    _ = Nat.card (signSubgroup K) := by exact hcard
    _ = 2 := by exact signSubgroup_card K p hp2

/--
（S010301 定理4(b)）標数が2でない場合，非零平方数の部分群は
指数2であり，二次指標の核と一致する．二次指標は全射である．
-/
theorem finiteField_squares_index_two_and_kernel (hp2 : p ≠ 2) :
    (squareSubgroup K).index = 2 ∧
      squareSubgroup K = (finiteFieldQuadraticCharacter K p hp2).ker ∧
      Function.Surjective (finiteFieldQuadraticCharacter K p hp2) := by
  constructor
  · exact squareSubgroup_index K p hp2
  · constructor
    · exact squareSubgroup_eq_quadraticCharacter_ker K p hp2
    · exact finiteFieldQuadraticCharacter_surjective K p hp2

/--
短完全系列 1 → Kˣ² → Kˣ → {±1} → 1 を，
包含写像の単射性，像と核の一致，二次指標の全射性で表現する．
-/
theorem finiteField_squares_shortExact (hp2 : p ≠ 2) :
    Function.Injective (squareSubgroup K).subtype ∧
      (squareSubgroup K).subtype.range = (finiteFieldQuadraticCharacter K p hp2).ker ∧
      Function.Surjective (finiteFieldQuadraticCharacter K p hp2) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact h
  · constructor
    · -- 包含写像の像は，もとの部分群そのものである．
      rw [Subgroup.range_subtype]
      exact squareSubgroup_eq_quadraticCharacter_ker K p hp2
    · exact finiteFieldQuadraticCharacter_surjective K p hp2

end QuadraticCharacter
end Squares

end SerreNumberTheory
