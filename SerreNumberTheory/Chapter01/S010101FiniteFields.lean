import Mathlib

namespace SerreNumberTheory

/-!
# 体の標数
-/


section Characteristic

/-!
## 整数環から体への自然な環準同型
-/

/--
整数環 `ℤ` から体 `K` への自然な環準同型を定義する．
整数 `n` を `K` の単位元の加法的整数倍に送る．
-/
def myIntCastHom (K : Type*) [Field K] : ℤ →+* K where
  toFun := fun n ↦ (n : K)
  map_zero' := by
    exact Int.cast_zero
  map_one' := by
    exact Int.cast_one
  map_add' := by
    intro m n
    exact Int.cast_add m n
  map_mul' := by
    intro m n
    exact Int.cast_mul m n

/--
自然な環準同型の作用は整数の標準的なキャストである．
-/
theorem myIntCastHom_apply
    (K : Type*) [Field K] (n : ℤ) :
    myIntCastHom K n = (n : K) := by
  rfl

/--
自然な環準同型の像は `K` の部分環である．
-/
def intCastHomRange (K : Type*) [Field K] :
    Subring K :=
  (myIntCastHom K).range

/--
自然な環準同型の像は整域である．
-/
theorem intCastHom_range_isDomain
    (K : Type*) [Field K] :
    IsDomain (myIntCastHom K).range := by

  -- 体 K は整域である．
  -- 整域の部分環は整域である．
  infer_instance

/-!
## 最小の正の整数による標数の定義
-/

/--
標数を，単位元の自然数倍が零元となる
最小の正の整数によって定義する．

p = 0 の場合：
単位元の正の整数倍が零元になることはない．

p > 0 の場合：
p は単位元の自然数倍が零元となる
最小の正の整数である．
-/
def MinCharP
    (K : Type*) [Field K]
    (p : ℕ) : Prop :=

  -- 標数が 0 の場合
  (p = 0 ∧
    ∀ n : ℕ, 0 < n → (n : K) ≠ 0)

  ∨

  -- 標数が正の場合
  (0 < p ∧
    (p : K) = 0 ∧
    ∀ n : ℕ, 0 < n → n < p → (n : K) ≠ 0)


/-!
## MinCharP と mathlib の CharP の同値性
-/

/--
mathlib の標数の定義 `CharP` から，
最小の正の整数による標数の定義 `MinCharP`
を導く．
-/
theorem minCharP_of_charP
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    MinCharP K p := by

  unfold MinCharP

  by_cases hp : p = 0

  · -- p = 0 の場合

    left

    constructor

    · exact hp

    · intro n hn

      intro hzero

      -- n の像が 0 ならば p ∣ n
      have hdvd : p ∣ n :=
        (CharP.cast_eq_zero_iff K p n).mp hzero

      -- p = 0 なので 0 ∣ n
      rw [hp] at hdvd

      -- 0 ∣ n ならば n = 0
      have hnzero : n = 0 :=
        zero_dvd_iff.mp hdvd

      -- n > 0 に矛盾する．
      exact (Nat.ne_of_gt hn) hnzero

  · -- p ≠ 0 の場合

    right

    have hp_pos : 0 < p :=
      Nat.pos_of_ne_zero hp

    refine ⟨hp_pos, ?_, ?_⟩

    · -- p の像は 0 である．

      exact
        (CharP.cast_eq_zero_iff K p p).mpr
          (dvd_refl p)

    · -- p より小さい正の整数の像は 0 でない．

      intro n hn hnp

      intro hzero

      -- n の像が 0 ならば p ∣ n
      have hdvd : p ∣ n :=
        (CharP.cast_eq_zero_iff K p n).mp hzero

      -- p ∣ n かつ n > 0 だから p ≤ n
      have hle : p ≤ n :=
        Nat.le_of_dvd hn hdvd

      -- n < p に矛盾する．
      exact (not_lt_of_ge hle) hnp


/--
最小の正の整数による標数の定義 `MinCharP` から，
mathlib の標数の定義 `CharP` を導く．
-/
theorem charP_of_minCharP
    (K : Type*) [Field K]
    (p : ℕ)
    (h : MinCharP K p) :
    CharP K p := by

  -- CharP の公理を示す．
  constructor

  intro n

  unfold MinCharP at h

  rcases h with h | h

  · -- p = 0 の場合

    obtain ⟨hp, hnonzero⟩ := h

    -- 0 ∣ n ↔ n = 0
    rw [hp, zero_dvd_iff]

    constructor

    · -- n の像が 0 ならば n = 0

      intro hn

      by_contra hn0

      have hn_pos : 0 < n :=
        Nat.pos_of_ne_zero hn0

      exact hnonzero n hn_pos hn

    · -- n = 0 ならば n の像は 0

      intro hn

      rw [hn, Nat.cast_zero]

  · -- p > 0 の場合

    obtain ⟨hp_pos, hpzero, hmin⟩ := h

    constructor

    · -- n の像が 0 ならば p ∣ n

      intro hn

      -- 除法の原理：
      -- n = n % p + p * (n / p)
      have hdiv :
          n % p + p * (n / p) = n :=
        Nat.mod_add_div n p

      -- 上の等式を K に移す．
      have hcast :
          ((n % p : ℕ) : K) +
            (p : K) * ((n / p : ℕ) : K) =
              (n : K) := by

        rw [← Nat.cast_mul, ← Nat.cast_add]

        rw [hdiv]

      -- p の像は 0 なので，
      -- 余りの像は n の像と等しい．
      have hrem :
          ((n % p : ℕ) : K) = 0 := by

        rw [hpzero, zero_mul, add_zero] at hcast

        exact hcast.trans hn

      -- 余りは p より小さい．
      have hrem_lt : n % p < p :=
        Nat.mod_lt n hp_pos

      -- p の最小性から余りは 0 である．
      have hrem_zero : n % p = 0 := by

        by_contra hne

        have hrem_pos : 0 < n % p :=
          Nat.pos_of_ne_zero hne

        exact
          hmin (n % p) hrem_pos hrem_lt hrem

      -- 余りが 0 なので p ∣ n
      exact
        Nat.dvd_iff_mod_eq_zero.mpr hrem_zero

    · -- p ∣ n ならば n の像は 0

      intro hdvd

      -- n = p * q と表せる．
      obtain ⟨q, hq⟩ := hdvd

      rw [hq, Nat.cast_mul]

      rw [hpzero, zero_mul]


/--
mathlib の標数の定義 `CharP` と，
最小の正の整数による標数の定義 `MinCharP`
は同値である．
-/
theorem charP_iff_minCharP
    (K : Type*) [Field K]
    (p : ℕ) :
    CharP K p ↔ MinCharP K p := by

  constructor

  · -- CharP → MinCharP

    intro h

    letI : CharP K p := h

    exact minCharP_of_charP K p

  · -- MinCharP → CharP

    intro h

    exact charP_of_minCharP K p h


/-!
## 標数と自然な環準同型の核
-/

/--
標数 `p` の体 `K` において，
自然数 `n` の像が零元であることと
`p` が `n` を割り切ることは同値である．
-/
theorem natCast_eq_zero_iff_char_dvd
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p]
    (n : ℕ) :
    (n : K) = 0 ↔ p ∣ n := by

  -- mathlib における標数の定義
  exact CharP.cast_eq_zero_iff K p n


/--
標数 `p` の体 `K` において，
整数 `n` の像が零元であることと
`p` が `n` を割り切ることは同値である．
-/
theorem intCast_eq_zero_iff_char_dvd
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p]
    (n : ℤ) :
    (n : K) = 0 ↔ (p : ℤ) ∣ n := by

  -- n < 0，n = 0，n > 0 の場合に分ける．
  rcases lt_trichotomy n 0 with hn | hn | hn

  · -- n < 0 の場合

    -- n の代わりに -n を考える．
    rw [← neg_eq_zero, ← Int.cast_neg, ← Int.dvd_neg]

    -- -n は非負なので自然数として扱える．
    lift -n to ℕ using
      Int.neg_nonneg.mpr (le_of_lt hn) with m

    rw [Int.cast_natCast]
    rw [natCast_eq_zero_iff_char_dvd K p]
    rw [Int.natCast_dvd_natCast]

  · -- n = 0 の場合

    subst n

    simp

  · -- n > 0 の場合

    -- n は自然数として扱える．
    lift n to ℕ using le_of_lt hn with m

    rw [Int.cast_natCast]
    rw [natCast_eq_zero_iff_char_dvd K p]
    rw [Int.natCast_dvd_natCast]


/--
自然な環準同型の核は `pℤ` である．
ただし，`p` は `K` の標数とする．

`Ideal.span {(p : ℤ)}` は
整数 `p` によって生成されるイデアルを表す．
-/
theorem intCastHom_ker_eq_span
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    RingHom.ker (myIntCastHom K) =
      Ideal.span ({(p : ℤ)} : Set ℤ) := by

  -- 両イデアルの所属条件が同値であることを示す．
  apply SetLike.ext

  intro n

  constructor

  · -- ker(f) ⊆ pℤ

    intro hn

    have hzero : myIntCastHom K n = 0 :=
      RingHom.mem_ker.mp hn

    have hcast : (n : K) = 0 := by

      rw [myIntCastHom_apply] at hzero

      exact hzero

    have hdvd : (p : ℤ) ∣ n :=
      (intCast_eq_zero_iff_char_dvd K p n).mp hcast

    exact Ideal.mem_span_singleton.mpr hdvd

  · -- pℤ ⊆ ker(f)

    intro hn

    have hdvd : (p : ℤ) ∣ n :=
      Ideal.mem_span_singleton.mp hn

    have hcast : (n : K) = 0 :=
      (intCast_eq_zero_iff_char_dvd K p n).mpr hdvd

    apply RingHom.mem_ker.mpr

    rw [myIntCastHom_apply]

    exact hcast


/--
標数が `0` であるとき，
自然な環準同型の核は零イデアルである．
-/
theorem intCastHom_ker_eq_zero
    (K : Type*) [Field K] [CharP K 0] :
    RingHom.ker (myIntCastHom K) = ⊥ := by

  -- 標数 p のとき，核は pℤ である．
  have h := intCastHom_ker_eq_span K 0

  -- 0ℤ は零イデアルである．
  simpa using h


/-!
## 体の標数は素数または 0
-/

/--
体 `K` の標数 `p` は `1` ではない．
-/
theorem field_char_ne_one
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    p ≠ 1 := by

  intro hp

  -- 標数の定義から p の K における像は 0．
  have hzero : (p : K) = 0 :=
    (natCast_eq_zero_iff_char_dvd K p p).mpr
      (dvd_refl p)

  -- p = 1 ならば K の単位元が零元となる．
  have hone : (1 : K) = 0 := by

    simpa only [hp, Nat.cast_one] using hzero

  -- 体では 1 ≠ 0 なので矛盾する．
  exact one_ne_zero hone


/--
体の標数は素数または `0` である．

標数が正の場合，その最小性と体の整域性を利用して
標数が素数であることを示す．
-/
theorem field_char_is_prime_or_zero
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    Nat.Prime p ∨ p = 0 := by

  by_cases hp0 : p = 0

  · -- p = 0 の場合

    exact Or.inr hp0

  · -- p ≠ 0 の場合

    left

    -- p ≠ 1
    have hp1 : p ≠ 1 :=
      field_char_ne_one K p

    -- p ≥ 2
    have hp2 : 2 ≤ p := by

      omega

    -- K において p の像は 0
    have hpcast : (p : K) = 0 :=
      (natCast_eq_zero_iff_char_dvd K p p).mpr
        (dvd_refl p)

    -- 素数の特徴付けを利用する．
    -- p は 2 以上であり，
    -- p より小さい2つの自然数の積では表せない．
    apply Nat.prime_iff_not_exists_mul_eq.mpr

    refine ⟨hp2, ?_⟩

    -- p = ab かつ a < p, b < p と仮定する．
    rintro ⟨a, b, ha, hb, hab⟩

    -- a ≠ 0
    have ha0 : a ≠ 0 := by

      intro h

      rw [h, zero_mul] at hab

      exact hp0 hab.symm

    -- b ≠ 0
    have hb0 : b ≠ 0 := by

      intro h

      rw [h, mul_zero] at hab

      exact hp0 hab.symm

    -- (a : K) * (b : K) = 0
    have hmul : (a : K) * (b : K) = 0 := by

      rw [← Nat.cast_mul, hab]

      exact hpcast

    -- K は整域なので零因子を持たない．
    have hzero :
        (a : K) = 0 ∨ (b : K) = 0 :=
      mul_eq_zero.mp hmul

    rcases hzero with hza | hzb

    · -- a の像が零元の場合

      have hdvd : p ∣ a :=
        (natCast_eq_zero_iff_char_dvd K p a).mp hza

      -- p ∣ a かつ a > 0 ならば p ≤ a
      have hle : p ≤ a :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd

      -- a < p に矛盾する．
      exact (not_lt_of_ge hle) ha

    · -- b の像が零元の場合

      have hdvd : p ∣ b :=
        (natCast_eq_zero_iff_char_dvd K p b).mp hzb

      -- p ∣ b かつ b > 0 ならば p ≤ b
      have hle : p ≤ b :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd

      -- b < p に矛盾する．
      exact (not_lt_of_ge hle) hb


/-!
## 自然な環準同型の像と商環の同型
-/

/--
環の準同型定理より，
整数環を自然な環準同型の核で割った商環は，
その環準同型の像と環同型である．
-/
noncomputable def intCastHom_quotientKerEquivRange
    (K : Type*) [Field K] :
    ℤ ⧸ RingHom.ker (myIntCastHom K) ≃+*
      (myIntCastHom K).range :=

  RingHom.quotientKerEquivRange (myIntCastHom K)


/--
標数 `p` の体 `K` に対して，
自然な環準同型の像は `ZMod p` と環同型である．

p = 0 の場合も含む．
-/
noncomputable def intCastHom_range_equiv_zmod
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    ZMod p ≃+* (myIntCastHom K).range := by

  -- ℤ / pℤ ≃ ZMod p
  let e₁ := Int.quotientSpanNatEquivZMod p

  -- ker(f) = pℤ
  have hker :=
    intCastHom_ker_eq_span K p

  -- ℤ / pℤ ≃ ℤ / ker(f)
  let e₂ := Ideal.quotEquivOfEq hker.symm

  -- ℤ / ker(f) ≃ f(ℤ)
  let e₃ := intCastHom_quotientKerEquivRange K

  -- 上記の環同型を合成する．
  exact e₁.symm.trans (e₂.trans e₃)


/--
標数 `0` の体 `K` に対して，
自然な環準同型の像は整数環と環同型である．
-/
noncomputable def intCastHom_range_equiv_int
    (K : Type*) [Field K] [CharP K 0] :
    ℤ ≃+* (myIntCastHom K).range :=

  -- ZMod 0 は整数環 ℤ である．
  intCastHom_range_equiv_zmod K 0


/-!
## Serre『数論講義』における標数の定義
-/

/--
Serre『数論講義』における標数の定義．

自然な環準同型 f : ℤ → K に対して，

・f(ℤ) ≃ ℤ の場合，標数は 0．
・f(ℤ) ≃ ZMod p（p は素数）の場合，標数は p．
-/
def SerreCharP
    (K : Type*) [Field K]
    (p : ℕ) : Prop :=

  -- 標数が 0 の場合
  (p = 0 ∧
    Nonempty (ℤ ≃+* (myIntCastHom K).range))

  ∨

  -- 標数が素数 p の場合
  (Nat.Prime p ∧
    Nonempty (ZMod p ≃+* (myIntCastHom K).range))


/-!
## SerreCharP と mathlib の CharP の同値性
-/

/--
mathlib の標数の定義から，
数論講義における標数の定義を導く．
-/
theorem serreCharP_of_charP
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    SerreCharP K p := by

  unfold SerreCharP

  -- 体の標数は素数または 0 である．
  rcases field_char_is_prime_or_zero K p
    with hp | hp

  · -- p が素数の場合

    right

    constructor

    · exact hp

    · -- ZMod p ≃ f(ℤ)

      exact ⟨intCastHom_range_equiv_zmod K p⟩

  · -- p = 0 の場合

    left

    constructor

    · exact hp

    · subst p

      -- ℤ ≃ f(ℤ)
      exact ⟨intCastHom_range_equiv_int K⟩


/--
自然な環準同型の像が `ZMod p` と環同型ならば，
K の標数は p である．

p = 0 の場合も含む．
-/
theorem charP_of_range_equiv_zmod
    (K : Type*) [Field K]
    (p : ℕ)
    (e : ZMod p ≃+* (myIntCastHom K).range) :
    CharP K p := by

  -- 環同型と包含写像を合成する．
  let i : ZMod p →+* K :=
    (myIntCastHom K).range.subtype.comp
      e.toRingHom

  -- i は単射である．
  have hi : Function.Injective i := by

    intro x y hxy

    -- 環同型 e は単射である．
    apply e.injective

    -- 部分環から K への包含写像は単射である．
    apply Subtype.ext

    exact hxy

  -- CharP の公理を示す．
  constructor

  intro n

  calc

    (n : K) = 0
        ↔ i (n : ZMod p) = 0 := by

          -- 環準同型は自然数キャストを保つ．
          rw [map_natCast]

    _ ↔ (n : ZMod p) = 0 := by

          constructor

          · -- i(n) = 0 → n = 0

            intro hzero

            apply hi

            rw [map_zero]

            exact hzero

          · -- n = 0 → i(n) = 0

            intro hzero

            rw [hzero, map_zero]

    _ ↔ p ∣ n := by

          -- ZMod p における剰余類の基本的性質
          exact ZMod.natCast_eq_zero_iff n p


/--
数論講義における標数の定義から，
mathlib の標数の定義を導く．
-/
theorem charP_of_serreCharP
    (K : Type*) [Field K]
    (p : ℕ)
    (h : SerreCharP K p) :
    CharP K p := by

  unfold SerreCharP at h

  rcases h with h | h

  · -- p = 0 の場合

    obtain ⟨hp, ⟨e⟩⟩ := h

    subst p

    -- ZMod 0 は整数環 ℤ である．
    exact charP_of_range_equiv_zmod K 0 e

  · -- p が素数の場合

    obtain ⟨hp, ⟨e⟩⟩ := h

    exact charP_of_range_equiv_zmod K p e


/--
数論講義における標数の定義 `SerreCharP` と
mathlib の標数の定義 `CharP` は同値である．
-/
theorem charP_iff_serreCharP
    (K : Type*) [Field K]
    (p : ℕ) :
    CharP K p ↔ SerreCharP K p := by

  constructor

  · -- CharP → SerreCharP

    intro h

    letI : CharP K p := h

    exact serreCharP_of_charP K p

  · -- SerreCharP → CharP

    intro h

    exact charP_of_serreCharP K p h


/--
数論講義における標数の定義 `SerreCharP` と，
最小の正の整数による標数の定義 `MinCharP`
は同値である．
-/
theorem serreCharP_iff_minCharP
    (K : Type*) [Field K]
    (p : ℕ) :
    SerreCharP K p ↔ MinCharP K p := by

  calc

    SerreCharP K p ↔ CharP K p :=
      (charP_iff_serreCharP K p).symm

    _ ↔ MinCharP K p :=
      charP_iff_minCharP K p


/-!
## 自然な環準同型の像の分数体
-/

/--
標数 `0` の体 `K` に対して，
自然な環準同型の像の分数体は
有理数体 `ℚ` と同型である．
-/
noncomputable def intCastHom_fractionRing_equiv_rat
    (K : Type*) [Field K] [CharP K 0] :
    ℚ ≃+* FractionRing (myIntCastHom K).range := by

  -- ℤ ≃ f(ℤ)
  let e := intCastHom_range_equiv_int K

  -- 環同型は分数体の同型を誘導する．
  -- ℚ は ℤ の分数体である．
  exact IsFractionRing.ringEquivOfRingEquiv e


/--
標数 `p > 0` の体 `K` に対して，
自然な環準同型の像の分数体は
有限体 `ZMod p` と同型である．
-/
noncomputable def intCastHom_fractionRing_equiv_zmod
    (K : Type*) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ZMod p ≃+* FractionRing (myIntCastHom K).range := by

  -- ZMod p ≃ f(ℤ)
  let e := intCastHom_range_equiv_zmod K p

  -- ZMod p は体なので，自分自身が分数体である．
  exact IsFractionRing.ringEquivOfRingEquiv e


/--
自然な環準同型の像の分数体を
もとの体 `K` に埋め込む．
-/
noncomputable def intCastHom_fractionRingEmbedding
    (K : Type*) [Field K] :
    FractionRing (myIntCastHom K).range →+* K := by

  -- f(ℤ) から K への包含写像
  let g : (myIntCastHom K).range →+* K :=
    (myIntCastHom K).range.subtype

  -- 包含写像は単射である．
  have hg : Function.Injective g := by

    intro x y h

    exact Subtype.ext h

  -- 分数体の普遍性によって準同型を拡張する．
  exact IsFractionRing.lift hg


/-!
## 標数 0 の体への有理数体の埋め込み
-/

/--
標数 `0` の体 `K` に対して，
有理数体 `ℚ` から `K` への自然な体準同型を構成する．
-/
noncomputable def ratEmbeddingOfCharZero
    (K : Type*) [Field K] [CharP K 0] :
    ℚ →+* K := by

  -- ℚ ≃ Frac(f(ℤ))
  let e :=
    intCastHom_fractionRing_equiv_rat K

  -- Frac(f(ℤ)) → K
  let g :=
    intCastHom_fractionRingEmbedding K

  -- 上記の2つの写像を合成する．
  exact g.comp e.toRingHom


/--
標数 `0` の体への有理数体の自然な準同型は単射である．
-/
theorem ratEmbeddingOfCharZero_injective
    (K : Type*) [Field K] [CharP K 0] :
    Function.Injective (ratEmbeddingOfCharZero K) := by

  -- 体からの環準同型は単射である．
  exact (ratEmbeddingOfCharZero K).injective


/-!
## 標数 p の体への ZMod p の埋め込み
-/

/--
自然な環準同型の像と `ZMod p` の同型を利用して，
`ZMod p` から `K` への自然な環準同型を構成する．
-/
noncomputable def myZModCastHom
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    ZMod p →+* K := by

  -- ZMod p ≃ f(ℤ)
  let e := intCastHom_range_equiv_zmod K p

  -- f(ℤ) → K
  let i := (myIntCastHom K).range.subtype

  -- ZMod p → f(ℤ) → K
  exact i.comp e.toRingHom


/--
`ZMod p` から `K` への自然な環準同型は単射である．
-/
theorem myZModCastHom_injective
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    Function.Injective (myZModCastHom K p) := by

  intro x y h

  -- ZMod p ≃ f(ℤ) は単射である．
  apply (intCastHom_range_equiv_zmod K p).injective

  -- f(ℤ) から K への包含写像も単射である．
  apply Subtype.ext

  exact h


/--
整数 `n` の剰余類は，
`K` における整数 `n` の像に送られる．
-/
theorem myZModCastHom_apply_intCast
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p]
    (n : ℤ) :
    myZModCastHom K p (n : ZMod p) = (n : K) := by

  -- 環準同型は整数キャストを保つ．
  exact map_intCast (myZModCastHom K p) n


/--
自作した自然な環準同型は，
mathlib の標準的な環準同型と等しい．
-/
theorem myZModCastHom_eq_castHom
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    myZModCastHom K p =
      ZMod.castHom (dvd_refl p) K := by

  -- 任意の元における写像の値が等しいことを示す．
  apply DFunLike.ext

  intro x

  -- ZMod p の任意の元は整数の剰余類として表せる．
  obtain ⟨n, rfl⟩ :=
    ZMod.intCast_surjective x

  -- どちらも環準同型であるため，
  -- 整数キャストを保つ．
  simp only [map_intCast]


/-!
## 標準的な代数構造の構成
-/

/--
標数 `p` の体 `K` に
`ZMod p` 上の標準的な代数構造を与える．

自然な環準同型 i : ZMod p → K を用いて，
スカラー倍を r • x := i(r) * x と定義する．
-/
noncomputable def myZModAlgebra
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    Algebra (ZMod p) K where

  -- 自然な環準同型
  algebraMap := myZModCastHom K p

  -- スカラー倍
  smul := fun r x ↦
    myZModCastHom K p r * x

  -- 環準同型の像は K の中心に含まれる．
  commutes' := by

    intro r x

    -- K は可換体である．
    exact mul_comm _ _

  -- スカラー倍と K の乗法の整合性
  smul_def' := by

    intro r x

    rfl


/--
自作した代数構造におけるスカラー倍の定義．
-/
theorem myZModAlgebra_smul_def
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p]
    (r : ZMod p) (x : K) :
    letI : Algebra (ZMod p) K := myZModAlgebra K p
    r • x = myZModCastHom K p r * x := by

  rfl


/--
自作した代数構造は
mathlib の標準的な代数構造と等しい．
-/
theorem myZModAlgebra_eq
    (K : Type*) [Field K]
    (p : ℕ) [CharP K p] :
    myZModAlgebra K p = ZMod.algebra K p := by

  -- 代数構造を定める環準同型が
  -- 一致することを示せばよい．
  apply Algebra.algebra_ext

  intro r

  change myZModCastHom K p r =
    ZMod.castHom (dvd_refl p) K r

  rw [myZModCastHom_eq_castHom]


end Characteristic


/-!
# Frobenius写像
-/

section Frobenius

variable (K : Type*) [Field K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] -- `K` の標数は素数`p`


/-! ## `p`乗写像 -/

section PowerMap

/--
`p`乗写像（Frobenius写像）を通常の関数として定義する．
-/
def myFrobeniusFun : K → K :=
  fun x ↦ x ^ p

omit [CharP K p] in
/--
`p`乗写像は `0` を `0` に送る．
-/
theorem myFrobeniusFun_zero :
    myFrobeniusFun K p 0 = 0 := by
  unfold myFrobeniusFun
  apply zero_pow
  exact (Fact.out : Nat.Prime p).ne_zero


omit [Fact p.Prime] [CharP K p] in
/--
`p`乗写像は `1` を `1` に送る．
-/
theorem myFrobeniusFun_one :
    myFrobeniusFun K p 1 = 1 := by
  unfold myFrobeniusFun
  exact one_pow p

omit [Fact p.Prime] [CharP K p] in
/--
`p`乗写像は乗法を保つ．
-/
theorem myFrobeniusFun_mul (x y : K) :
    myFrobeniusFun K p (x * y) = myFrobeniusFun K p x * myFrobeniusFun K p y := by
  unfold myFrobeniusFun
  exact mul_pow x y p

/--
標数 `p` では，`p`乗写像は加法を保つ．
-/
theorem myFrobeniusFun_add (x y : K) :
    myFrobeniusFun K p (x + y) = myFrobeniusFun K p x + myFrobeniusFun K p y := by
  unfold myFrobeniusFun
  exact add_pow_expChar x y p

end PowerMap


/-! ## Frobenius環準同型 -/

section RingHom

/--
`x ↦ x ^ p`で与えられるFrobenius環準同型．
（写像`myFrobeniusFun`を準同型として定義し直す）
-/
def myFrobenius : K →+* K where -- `→+*` : 準同型（加法`+`と乗法`*`を保つ）
  toFun := myFrobeniusFun K p

  map_zero' := by
    exact myFrobeniusFun_zero K p

  map_one' := by
    exact myFrobeniusFun_one K p

  map_add' := by
    intro x y
    exact myFrobeniusFun_add K p x y

  map_mul' := by
    intro x y
    exact myFrobeniusFun_mul K p x y

/--
自作したFrobenius環準同型の値は `x ^ p` である．
（`myFrobenius K p x = x ^ p`を`simp`で使えるようにする）
-/
@[simp]
theorem myFrobenius_apply (x : K) :
    myFrobenius K p x = x ^ p := by
  rfl

/--
自作したFrobenius環準同型は，
Mathlibの`frobenius`と一致する．
-/
theorem myFrobenius_eq_frobenius :
    myFrobenius K p = frobenius K p := by
  apply RingHom.ext
  intro x
  rw [myFrobenius_apply, frobenius_def]

/--
体から体への環準同型は単射である．
（Mathlibの`RingHom.injective` を体の場合に特殊化したもの）
-/
theorem fieldRingHom_injective
    {K L : Type*} [Field K] [Field L]
    (f : K →+* L) :
    Function.Injective f := by
  exact f.injective

/--
自作したFrobenius環準同型は単射である．
-/
theorem myFrobenius_injective :
    Function.Injective (myFrobenius K p) := by
      -- InfoViewの`⇑`は環準同型`K →+* K`を写像`K → K`とみるという意味
  exact fieldRingHom_injective (myFrobenius K p)

end RingHom

/-! ## Frobenius写像の像との同型 -/

section Equivalence

/--
自作したFrobenius写像の像を部分体`K^p`として取り，
その元からなる型に名前をつけている．
-/
abbrev MyFrobeniusPowers : Type _ := -- `abbrev` : 長い型や式に、読みやすい短い名前をつける
  (myFrobenius K p).fieldRange

/--
Frobenius写像の終域を、その像 `K^p` に制限する．
-/
def myFrobeniusToPowers :
    K →+* MyFrobeniusPowers K p :=
  (myFrobenius K p).rangeRestrictField

/--
像に終域を制限したFrobenius写像は全単射である．
-/
theorem myFrobeniusToPowers_bijective :
    Function.Bijective (myFrobeniusToPowers K p) := by
  constructor

  · -- 単射性
    intro x y hxy
    apply myFrobenius_injective K p
    exact congrArg Subtype.val hxy

  · -- 全射性
    intro z
    rcases z with ⟨zValue, hz⟩
    rcases hz with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx

/--
Frobenius写像`K → K^p`は環同型．
-/
noncomputable def myFrobeniusEquivPowers :
    K ≃+* MyFrobeniusPowers K p := by
  apply RingEquiv.ofBijective (myFrobeniusToPowers K p)
  exact myFrobeniusToPowers_bijective K p

end Equivalence

end Frobenius

/-!
# 有限体の位数
-/

section FiniteFieldCardinality

/--
（S010101定理1前半）
有限体の標数は素数である．
-/
theorem finiteField_char_is_prime
    (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [CharP K p] :
    Nat.Prime p := by
  rcases field_char_is_prime_or_zero K p with hp | hp
  · -- p=素数
    exact hp
  · -- p=0
    have hp_ne_zero : p ≠ 0 := by -- 矛盾を導いて示す
      exact CharP.char_ne_zero_of_finite K p
    have hFalse : False := by
      apply hp_ne_zero
      exact hp
    exact hFalse.elim

variable (K : Type*) [Field K] [Fintype K] -- `K`は有限体
variable (p : ℕ) [Fact p.Prime] [CharP K p] --有限体`K`の標数は素数`p`

/--
標数 `p` の有限体 `K` に標準的な `ZMod p`-代数構造を入れる．
（`K` を `ZMod p` 上の多元環とする．）
これにより `K` を `ZMod p` 上のベクトル空間として扱える．
-/
local instance : Algebra (ZMod p) K :=
  ZMod.algebra K p

/--
標数`p`の有限体`K`の位数は，
`ZMod p`上の次元を指数とする`p`の冪である．
-/
theorem finiteField_card_eq_pow_finrank :
    Fintype.card K = -- Fintype : 有限個の元を持つ型
      p ^ Module.finrank (ZMod p) K := by

  -- `ZMod p`上の`K`の基底を選ぶ
  let b := Module.finBasis (ZMod p) K

  calc
    -- `K`の元は基底に関する係数の組と一対一に対応する
    Fintype.card K
      = Fintype.card (Fin (Module.finrank (ZMod p) K) → ZMod p) := by
        -- (Fin (Module.finrank (ZMod p) K) → ZMod p) : 関数全体の集合
      exact Fintype.card_congr b.equivFun.toEquiv
        -- Fintype.card_congr : 全単射があれば濃度が等しい
        -- b.equivFun : 基底bから(ZMod p)への線形同型
        -- toEquiv : 線形同型を単なる全単射として扱う

    -- n 個の係数があり，各係数には |ZMod p| 通りの選択肢がある
    _ = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) K := by
      exact Fintype.card_pi_const (ZMod p) (Module.finrank (ZMod p) K)

    -- ZMod p の位数は p
    _ = p ^ Module.finrank (ZMod p) K := by
      rw [ZMod.card]

/--
（S010101定理1後半）
`K`が`ZMod p`上`f`次元ならば，`K`の位数は`p ^ f`である．
（finiteField_card_eq_pow_finrankの結果をModule.finrank (ZMod p) K = fで書き換えている．）
-/
theorem finiteField_card_eq_pow
    (f : ℕ)
    (hfinrank : Module.finrank (ZMod p) K = f) :
      -- Module.finrank (ZMod p) K = f となるように f : ℕ を取る．
    Fintype.card K = p ^ f := by
  rw [
    finiteField_card_eq_pow_finrank K p,
      -- finiteField_card_eq_pow_finrank の結果を適応
    hfinrank
      -- 仮定より，Module.finrank (ZMod p) K = f を適応
  ]

end FiniteFieldCardinality

/-!
# 代数閉体内の有限部分体
-/

section FiniteSubfieldInAlgebraicClosure

variable (Ω : Type*) [Field Ω]
variable (p f : ℕ) [Fact p.Prime] [CharP Ω p]

/--
標数`p`の体`Ω`において，
`x ^ (p ^ f) = x`を満たす元全体がなす集合は`Ω`の部分体になる．
-/
def frobeniusFixedSubfield : Subfield Ω where

  -- 部分体を構成する元の集合を定義
  carrier := {x : Ω | (iterateFrobenius Ω p f) x = x}
    -- interateFrobenius Ω p f : (x : Ω) ↦ (x ^ p ^ f : Ω)

  -- 0を含む
  zero_mem' := by
    change (iterateFrobenius Ω p f) 0 = 0
      -- 集合の定義を展開
    exact (iterateFrobenius Ω p f).map_zero
      -- RingHom.map_zero : 環準同型は0を0に送る

  -- 1を含む
  one_mem' := by
    change (iterateFrobenius Ω p f) 1 = 1
    exact (iterateFrobenius Ω p f).map_one
      -- RingHom.map_one : 環準同型は1を1に送る

  -- 加法について閉じている
  add_mem' := by
    intro x y hx hy
    change (iterateFrobenius Ω p f) x = x at hx
    change (iterateFrobenius Ω p f) y = y at hy
    change (iterateFrobenius Ω p f) (x + y) = x + y
    rw [(iterateFrobenius Ω p f).map_add, hx, hy]
      -- RingHom.map_add : 環準同型は加法を保つ（f (a + b) = f a + f b）

  -- 乗法について閉じている
  mul_mem' := by
    intro x y hx hy
    change (iterateFrobenius Ω p f) x = x at hx
    change (iterateFrobenius Ω p f) y = y at hy
    change (iterateFrobenius Ω p f) (x * y) = x * y
    rw [(iterateFrobenius Ω p f).map_mul, hx, hy]
      -- RingHom.map_mul : 環準同型は乗法を保つ（f (a * b) = f a * f b）

  -- 加法逆元について閉じている
  neg_mem' := by
    intro x hx
    change (iterateFrobenius Ω p f) x = x at hx
    change (iterateFrobenius Ω p f) (-x) = -x
    rw [(iterateFrobenius Ω p f).map_neg, hx]
      -- RingHom.map_neg : f (-x) = -f x

  -- 乗法逆元について閉じている
  inv_mem' := by
    intro x hx
    change (iterateFrobenius Ω p f) x = x at hx
    change (iterateFrobenius Ω p f) x⁻¹ = x⁻¹
    rw [iterateFrobenius_def] at hx ⊢
      -- iterateFrobenius_def : (iterateFrobenius R p n) x = x ^ p ^ n
    rw [inv_pow, hx]
      -- inv_pow : a⁻¹ ^ n = (a ^ n)⁻¹

#check inv_zero

example : (0 : Ω)⁻¹ = 0 := by
  exact inv_zero

example : (0 : Ω)⁻¹ * 0 = 0 := by
  rw [inv_zero]
  exact zero_mul 0

#check mul_inv_cancel₀

/--
`x`が`frobeniusFixedSubfield Ω p f`に属することと，
`x ^ (p ^ f) = x`であることは同値である．
-/
@[simp]
theorem mem_frobeniusFixedSubfield_iff
    (x : Ω) :
    x ∈ frobeniusFixedSubfield Ω p f ↔ x ^ (p ^ f) = x := by
  change (iterateFrobenius Ω p f) x = x ↔ x ^ (p ^ f) = x
  rw [iterateFrobenius_def]

/--
`x`が`frobeniusFixedSubfield Ω p f`に属することと，
`X ^ (p ^ f) - X`の根であることは同値である．
-/
theorem mem_frobeniusFixedSubfield_iff_isRoot
    (x : Ω) :
    x ∈ frobeniusFixedSubfield Ω p f ↔
      Polynomial.IsRoot (Polynomial.X ^ (p ^ f) - Polynomial.X) x := by
  rw [mem_frobeniusFixedSubfield_iff]
  change
    x ^ (p ^ f) = x ↔
    Polynomial.eval x (Polynomial.X ^ (p ^ f) - Polynomial.X) = 0
  rw [
      -- (X^{p^f} - X)(x)
    Polynomial.eval_sub,
      -- (X^{p^f})(x) - X(x)
    Polynomial.eval_pow,
      -- (X(x))^{p^f} - X(x)
    Polynomial.eval_X
      -- x^{p^f} - x
  ]
  -- x ^ p ^ f = x ↔ x ^ p ^ f - x = 0
  constructor
  · -- x ^ p ^ f = x → x ^ p ^ f - x = 0
    intro hx
    exact sub_eq_zero.mpr hx
  · -- x ^ p ^ f - x = 0 → x ^ p ^ f = x
    intro hx
    exact sub_eq_zero.mp hx

omit [Fact p.Prime] [CharP Ω p] in
/--
代数閉体`Ω`上で，
`X ^ (p ^ f) - X`は完全に分解する．
-/
theorem frobeniusPolynomial_splits
    [IsAlgClosed Ω] :
      -- Ω : 代数閉体
    (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).Splits := by
      -- : Polynomial Ω : Ω上の多項式であることを指定
      -- Polynomial.Splits : その多項式が完全に分解するという命題
  exact IsAlgClosed.splits (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω)
      -- IsAlgClosed.splits P : 代数閉体上の多項式Pは完全に分解する


omit [Fact p.Prime] in
/--
標数 `p` の体 `Ω` において，
`X ^ (p ^ f) - X` の形式的微分は `-1` である．
-/
theorem frobeniusPolynomial_derivative
    (hf : f ≠ 0) :
    (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).derivative = -1 := by
      -- Polynomial.derivative : その多項式の形式的微分

  -- 標数pではp^fが0になる
  have hcoeff : ((p ^ f : ℕ) : Ω) = 0 := by
    -- ((p ^ f : ℕ) : Ω) 自然数p^fを体Ωの元（pᶠ·1_Ω）として考える
    apply (CharP.cast_eq_zero_iff Ω p (p^f)).mpr
      -- CharP.cast_eq_zero_iff Ω p x : x = 0 ↔ p ∣ x
    exact dvd_pow_self p hf
      -- dvd_pow_self a (n ≠ 0) : a | aⁿ

  -- 微分の計算
  rw [
    -- (X^{p^f} - X)' = -1
    Polynomial.derivative_sub,
    -- (X^{p^f})' - X' = -1
    Polynomial.derivative_X_pow,
    -- {p^f}X^{p^f-1} - X' = -1
    Polynomial.derivative_X,
    -- {p^f}X^{p^f-1} - 1 = -1
  ]

  -- p ^ f = 0 を代入して整理する
  simp [hcoeff]

omit [Fact (Nat.Prime p)] in
/--
標数 `p` において，
`X ^ (p ^ f) - X` は分離多項式である．
-/
theorem frobeniusPolynomial_separable
    (hf : f ≠ 0) :
    (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).Separable := by
      -- Polynomial.Separable : その多項式が分離多項式
      --  ( Mathlibでは分離多項式を，もとの多項式とその形式的微分が互いに素である多項式と定義している )
  rw [
    Polynomial.separable_def,
      -- Polynomial.separable_def : Polynomial.Separable ↔ もとの多項式とその形式的微分が互いに素
    frobeniusPolynomial_derivative Ω p f hf
      -- 標数 `p` の体 `Ω` において，`X ^ (p ^ f) - X` の形式的微分は `-1`
  ]
  exact isCoprime_one_right.neg_right
    -- isCoprime_one_right : 任意のxと1は互いに素
    -- IsCoprime.neg_right : xとyが互いに素 → xと-yも互いに素

omit [CharP Ω p] in
/--
`f ≠ 0`ならば，
`X ^ (p ^ f) - X`の次数は`p ^ f`である．
-/
theorem frobeniusPolynomial_natDegree
    (hf : f ≠ 0) :
    (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).natDegree = p ^ f := by
      -- Polynomial.natDegree : その多項式の次数．ただし，零多項式の次数は0とする．

  -- 1 < p
  have hp_one_lt : 1 < p := by
    apply Nat.Prime.one_lt
      -- Nat.Prime.one_lt : 素数は1よりも大きい
    exact (Fact.out : Nat.Prime p)
      -- 型クラス Fact に格納されている命題の証明を取り出す

  -- 1 < p ^ f
  have hpow_one_lt : 1 < p ^ f := by
    exact Nat.one_lt_pow hf hp_one_lt
      -- Nat.one_lt_pow : n ≠ 0, 1 < a → 1 < a ^ n

  -- deg(X ^ (p ^ f) - X) = p ^ f
  calc
    -- deg(X ^ (p ^ f) - X) = deg(X ^ (p ^ f))
    (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).natDegree
      = (Polynomial.X ^ (p ^ f) : Polynomial Ω).natDegree := by
        apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          -- q.natDegree < p.natDegree → (p - q).natDegree = p.natDegree
        simp only [
          Polynomial.natDegree_X,
            -- Polynomial.X.natDegree = 1
          Polynomial.natDegree_X_pow
            -- (Polynomial.X ^ n).natDegree = n
        ]
        exact hpow_one_lt

    -- deg(X ^ (p ^ f)) = p ^ f
    _ = p ^ f := by
        exact Polynomial.natDegree_X_pow (p ^ f)

/--
代数閉体`Ω`において，
`X ^ (p ^ f) - X`の異なる根の個数は`p ^ f`である．
-/
theorem frobeniusPolynomial_rootSet_card
    [IsAlgClosed Ω]
    (hf : f ≠ 0) :
    Fintype.card
      ((Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).rootSet Ω)
        -- Polynomial.rootSet : 多項式の根全体からなる集合
        -- ↑ : 根からなる集合を根からなる型に変換 -- なくてもよい
      = p ^ f := by
  calc
    -- Card((X ^ (p ^ f) - X)の根) = deg(X ^ (p ^ f) - X)
    Fintype.card
      ((Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).rootSet Ω)
      = (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).natDegree := by
        apply Polynomial.card_rootSet_eq_natDegree
          -- pが分離多項式，pが完全に分解する → Fintype.card ↑(p.rootSet K) = p.natDegree

        · -- pが分離多項式
          exact frobeniusPolynomial_separable Ω p f hf

        · -- pが完全に分解する
          -- 代数閉体Ω上で， X ^ (p ^ f) - Xは完全に分解する
          have hsplit :
              (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).Splits := by
            exact frobeniusPolynomial_splits Ω p f
          -- Ω上の多項式をΩ上の多項式に送っても変わらない
          have hmap :
              Polynomial.map (algebraMap Ω Ω)
                (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω)
                = (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω) := by
            simp
          rw [hmap]
          exact hsplit

    -- deg(X ^ (p ^ f) - X) = p ^ f
    _ = p ^ f := by
      exact frobeniusPolynomial_natDegree Ω p f hf

/--
`frobeniusFixedSubfield Ω p f`の台集合は，
`X ^ (p ^ f) - X`の根集合と一致する．
-/
theorem frobeniusFixedSubfield_carrier_eq_rootSet
    (hf : f ≠ 0) :
    (frobeniusFixedSubfield Ω p f).carrier
      = ((Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).rootSet Ω) := by
        -- : .carrier : 台集合を取り出す
  let P : Polynomial Ω := Polynomial.X ^ (p ^ f) - Polynomial.X

  -- Pは0ではない
  have hP_ne : P ≠ 0 := by
    change (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω) ≠ 0
    exact (frobeniusPolynomial_separable Ω p f hf).ne_zero
      -- Polynomial.Separable.ne_zero : 分離多項式は0ではない

  ext x
  change (x ∈ frobeniusFixedSubfield Ω p f) ↔ x ∈ P.rootSet Ω
  rw [Polynomial.mem_rootSet_of_ne hP_ne]
    -- a ∈ p.rootSet S ↔ p(a) = 0
  simpa [P, Polynomial.IsRoot] using (mem_frobeniusFixedSubfield_iff_isRoot Ω p f x)

/--
代数閉体`Ω`の部分体`frobeniusFixedSubfield Ω p f`は，
`p ^ f`個の元を持つ．
-/
theorem frobeniusFixedSubfield_natCard
    [IsAlgClosed Ω]
    (hf : f ≠ 0) :
    Nat.card (frobeniusFixedSubfield Ω p f) = p ^ f := by
  let P : Polynomial Ω := Polynomial.X ^ (p ^ f) - Polynomial.X

  -- frobeniusFixedSubfieldとPの根全体の集合の間に全単射を構成する
  let e : frobeniusFixedSubfield Ω p f ≃ ↑(P.rootSet Ω) := by
    exact Equiv.setCongr (frobeniusFixedSubfield_carrier_eq_rootSet Ω p f hf)
      -- Equiv.setCongr : 2つの集合が等しければ全単射が存在する

  -- |frobeniusFixedSubfield| = p ^ f
  calc
    Nat.card (frobeniusFixedSubfield Ω p f)
      = Nat.card ↑(P.rootSet Ω) := by
      exact Nat.card_congr e
        -- Nat.card_congr : 全単射が存在するなら，濃度が等しい

    _ = Fintype.card ↑(P.rootSet Ω) := by
      exact Nat.card_eq_fintype_card

    _ = p ^ f := by
      simpa [P] using
        frobeniusPolynomial_rootSet_card Ω p f hf

/--
`Ω`の有限部分体で`p ^ f`個の元を持つものは，
`frobeniusFixedSubfield Ω p f`に含まれる．
-/
theorem subfield_le_frobeniusFixedSubfield
    (L : Subfield Ω)
    [Fintype L]
    (hcard : Fintype.card L = p ^ f) :
    L ≤ frobeniusFixedSubfield Ω p f := by
      -- ≤ : 集合の包含関係を表す
      --  (Leanでは型によって≤の意味が変わる．ここでは部分体の包含関係を表している．)
  intro x hx
  rw[mem_frobeniusFixedSubfield_iff]
  let y : L := ⟨x, hx⟩
    -- L : Subfield Ωを部分型{x : Ω // x ∈ L}として扱う

  have hy : y ^ Fintype.card L = y := by
    by_cases hy0 : y = 0
    · -- 場合①：y = 0のとき
      rw[hy0]
      apply zero_pow
      exact Fintype.card_ne_zero
        -- Fintype.card α ≠ 0
    · -- 場合②：y ≠ 0のとき
      have hy_order : y ^ (Fintype.card L - 1) = 1 := by
        calc
          y ^ (Fintype.card L - 1)
              = (Units.mk0 y hy0 ^ (Fintype.card L - 1) : Lˣ).val := by
                -- Units.mk0 : 非零元から単元を構成する（有限体Lの非零元を乗法群Lˣの元として扱う）
                -- Lˣ : 体Lの乗法群を表す型
                -- .val : Lˣの項から値（型はL）を取り出す
                rw [Units.val_pow_eq_pow_val]
                  -- Units.val_pow_eq_pow_val : ((u : Lˣ) ^ n).val = (u.val : L) ^ n
                  --   単元を累乗してから値を取り出しても、先に値を取り出してから累乗しても結果は同じ
                rw [Units.val_mk0]
                  -- Units.val_mk0 : (Units.mk0 y hy0 : Lˣ).val = (y : L)
                  --   元の体の非零元を単元に変換してから .val で取り出すと，元の値に戻る
            _ = 1 := by
                classical
                  -- Fintype.card_unitsを使うために必要
                  --   [DecidableEq α]で排中律を使っている
                rw [← Fintype.card_units]
                  -- Fintype.card αˣ = Fintype.card α - 1
                rw [pow_card_eq_one]
                  -- (x : G) ^ Fintype.card G = 1 （ラグランジュの定理）
                rfl
      rw [
        ← Nat.succ_pred_eq_of_pos Fintype.card_pos,
          -- Nat.succ_pred_eq_of_pos : 0 < n → n.pred.succ = n
          --   n.predはn-1，n.succはn+1だから，n.pred.succはn-1+1
          -- Fintype.card_pos : 0 < Fintype.card α
        pow_succ,
          -- pow_succ : a ^ (n + 1) = a ^ n * a
        Nat.pred_eq_sub_one,
          -- Nat.pred_eq_sub_one : n.pred = n - 1
        hy_order,
        one_mul
      ]

  have hyΩ : (y : Ω) ^ Fintype.card L = (y : Ω) := by
    exact congrArg (fun z : L => (z : Ω)) hy
      -- congrArg : a = b → f(a) = f(b)
      -- (fun z : L => (z : Ω))はLからΩへの包含写像
  change (y : Ω) ^ (p ^ f) = (y : Ω)
  rw [← hcard]
  exact hyΩ

/--
代数閉体`Ω`において，`p ^ f`個の元を持つ部分体は，
`frobeniusFixedSubfield Ω p f`に等しい．
-/
theorem subfield_eq_frobeniusFixedSubfield
    [IsAlgClosed Ω]
    (L : Subfield Ω)
    [Fintype L]
    (hf : f ≠ 0)
    (hcard : Fintype.card L = p ^ f) :
    L = frobeniusFixedSubfield Ω p f := by
  apply SetLike.coe_injective
    -- SetLike.coe_injective : 部分体の台集合同士が等しければ部分体同士も等しい
    --   Function.Injective : ∀ x y, f x = f y → x = y
    --   SetLike.coe : 台集合を取り出す関数
    --   OutParam : 型クラスの探索において、どの型引数をインスタンスから決定するかを指定する仕組み
  apply Set.Finite.eq_of_subset_of_card_le
    -- Set.Finite.eq_of_subset_of_card_le : 有限集合S,Tについて，S⊆T,|T|≤|S| → S=T

  · -- (frobeniusFixedSubfield Ω p f)は有限集合
    change (frobeniusFixedSubfield Ω p f).carrier.Finite
    rw [frobeniusFixedSubfield_carrier_eq_rootSet Ω p f hf]
      -- frobeniusFixedSubfield Ω p fの台集合は， X ^ (p ^ f) - Xの根集合と一致する
    exact (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial Ω).rootSet_finite Ω
      -- Polynomial.rootSet_finite : 体上の非零多項式の根集合は有限

  · -- L ⊆ (frobeniusFixedSubfield Ω p f)
    exact subfield_le_frobeniusFixedSubfield Ω p f L hcard

  · -- |(frobeniusFixedSubfield Ω p f)| ≤ |L|
      -- 両辺は，部分体 → ↑部分体の台集合 → ↑↑部分体の台集合の元からなる部分型，と型強制される
    change Nat.card (frobeniusFixedSubfield Ω p f) ≤ Nat.card L
    rw [
      frobeniusFixedSubfield_natCard Ω p f hf,
        -- 代数閉体Ωの部分体(frobeniusFixedSubfield Ω p f)は， p ^ f個の元を持つ
      Nat.card_eq_fintype_card,
        -- Nat.card_eq_fintype_card : Nat.card α = Fintype.card α
        --   Finite α : αは有限である
        --   Fintyoe α : αの全要素を列挙できる
      hcard
    ]

/--
代数閉体`Ω`の中には，`p ^ f`個の元を持つ部分体が一意に存在する．
その部分体は`frobeniusFixedSubfield Ω p f`である．
-/
theorem existsUnique_subfield_natCard_eq_pow
    [IsAlgClosed Ω]
    (hf : f ≠ 0) :
    ∃! L : Subfield Ω, Nat.card L = p ^ f := by
      -- ∃! : ExsitsUnipueという命題を表す記法

    -- 存在すること
    refine ⟨
      frobeniusFixedSubfield Ω p f,
        -- 存在する部分体の具体例
      frobeniusFixedSubfield_natCard Ω p f hf,
        -- その部分体の位数はp^fである
      ?_
        -- （残りのgoal）他に条件を満たす部分体があればそれは具体例であげた部分体と等しい
    ⟩

    -- 一意性
    intro L hL
    have hpow_pos : 0 < p ^ f := by
      exact pow_pos (Fact.out : Nat.Prime p).pos f
        -- pow_pos : 0 < a → 0 < a ^ n
        -- Nat.Prime.pos : pが素数 → 0 < p

    have hL_ne : Nat.card L ≠ 0 := by
      rw [hL]
      exact ne_of_gt hpow_pos
        -- ne_of_gt : b < a → a ≠ b
        -- Nat.cardは無限型に対して0を返す

    letI : Finite L := by
      exact Nat.finite_of_card_ne_zero hL_ne
        -- Nat.finite_of_card_ne_zero : Nat.card α ≠ 0 → Finite α

    letI : Fintype L := by
      exact Fintype.ofFinite L

    have hcard : Fintype.card L = p ^ f := by
      rw [← Nat.card_eq_fintype_card]
      exact hL

    exact subfield_eq_frobeniusFixedSubfield Ω p f L hf hcard

end FiniteSubfieldInAlgebraicClosure

/-!
# 有限体の一意性
-/

section FiniteFieldUniqueness

variable (K : Type*) [Field K] [Fintype K]
variable (p f : ℕ) [Fact p.Prime] [CharP K p]

local instance : Algebra (ZMod p) K :=
  ZMod.algebra K p

/--
標数 `p` の有限体 `K` を，`ZMod p` の代数閉包に埋め込む．
-/
noncomputable def finiteFieldEmbeddingIntoClosure :
    K →ₐ[ZMod p] AlgebraicClosure (ZMod p) := by

  -- 有限次元拡大は代数拡大である
  letI : Algebra.IsAlgebraic (ZMod p) K :=
    Algebra.IsAlgebraic.of_finite (ZMod p) K

  -- 代数拡大から代数閉体への埋め込み
  exact IsAlgClosed.lift

/--
有限体 `K` を `ZMod p` の代数閉包に埋め込んだときの像．
-/
noncomputable def finiteFieldImageInClosure :
    Subfield (AlgebraicClosure (ZMod p)) :=
  (finiteFieldEmbeddingIntoClosure K p).toRingHom.fieldRange
    -- AlgHom.toRingHom : 代数準同型は環準同型
    -- RingHom.fieldRange : 環準同型の像を部分体として取り出す

/--
`K` を代数閉包に埋め込んだ像の位数は，元の有限体 `K` の位数 `p ^ f` に等しい．
-/
theorem finiteFieldImageInClosure_natCard
    (hcard : Fintype.card K = p ^ f) :
    Nat.card (finiteFieldImageInClosure K p) = p ^ f := by

  -- φ : K から ((ZMod p)の代数閉包) への環準同型
  let φ : K →+* AlgebraicClosure (ZMod p) :=
    (finiteFieldEmbeddingIntoClosure K p).toRingHom

  calc
    Nat.card (finiteFieldImageInClosure K p)
        = Nat.card φ.fieldRange := by
            rfl

    _ = Nat.card K := by
          exact Nat.card_congr (φ.rangeRestrictFieldEquiv.symm.toEquiv)
            -- RingHom.rangeRestrictFieldEquiv : 体から環準同型の像への体同型を構成
            -- RingEquiv.symm : 環同型の逆写像を環同型として構成
            -- RingEquiv.toEquiv : 環同型は全単射
            -- Nat.card_congr : 全単射があれば濃度が等しい

    _ = Fintype.card K := by
          exact Nat.card_eq_fintype_card

    _ = p ^ f := by
          exact hcard

/--
位数 `p ^ f` の有限体 `K` を代数閉包に埋め込むと，
その像は `frobeniusFixedSubfield` と一致する．
-/
theorem finiteFieldImage_eq_frobeniusFixedSubfield
    (hf : f ≠ 0)
    (hcard : Fintype.card K = p ^ f) :
    finiteFieldImageInClosure K p =
      frobeniusFixedSubfield (AlgebraicClosure (ZMod p)) p f := by

  obtain ⟨L, _, hUnique⟩ :=
    existsUnique_subfield_natCard_eq_pow (AlgebraicClosure (ZMod p)) p f hf
      -- L : 存在する部分体
      -- hUnique : 一意性の証明

  -- 埋め込んだ像の位数は p ^ f
  have hImage : Nat.card (finiteFieldImageInClosure K p) = p ^ f := by
    exact finiteFieldImageInClosure_natCard K p f hcard

  -- Frobenius固定部分体の位数も p ^ f
  have hFixed :
      Nat.card (frobeniusFixedSubfield (AlgebraicClosure (ZMod p)) p f) = p ^ f := by
    exact frobeniusFixedSubfield_natCard (AlgebraicClosure (ZMod p)) p f hf

  -- 一意性から両者は等しい
  calc
    finiteFieldImageInClosure K p
      = L := by
        exact hUnique (finiteFieldImageInClosure K p) hImage

    _ = frobeniusFixedSubfield (AlgebraicClosure (ZMod p)) p f := by
        exact (hUnique (frobeniusFixedSubfield (AlgebraicClosure (ZMod p)) p f) hFixed).symm

/--
位数が `p ^ f` の有限体 `K` は，
代数閉包内の `frobeniusFixedSubfield` と体同型（環同型）である．
-/
noncomputable def finiteFieldRingEquivFixedSubfield
    (hf : f ≠ 0)
    (hcard : Fintype.card K = p ^ f) :
    K ≃+* frobeniusFixedSubfield
      (AlgebraicClosure (ZMod p)) p f := by

  -- K から代数閉包への環準同型
  let φ : K →+* AlgebraicClosure (ZMod p) :=
    (finiteFieldEmbeddingIntoClosure K p).toRingHom

  -- その像は Frobenius 固定部分体に等しい
  have hImage :
      φ.fieldRange = frobeniusFixedSubfield (AlgebraicClosure (ZMod p)) p f := by
    exact finiteFieldImage_eq_frobeniusFixedSubfield K p f hf hcard

  -- K ≃ φ(K) と φ(K) = F_q を組み合わせる
  exact φ.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hImage)
    -- RingHom.rangeRestrictFieldEquiv : 環準同型の終域を像に制限すると環同型ができる
    -- RingEquiv.subfieldCongr : S = T ならば，SとTは同型

omit [Fact (Nat.Prime p)] [CharP K p] in
/--
位数が `p ^ f` である有限体では，指数 `f` は `0` ではない．
-/
theorem finiteField_pow_exponent_ne_zero
    (hcard : Fintype.card K = p ^ f) : f ≠ 0 := by

  -- hf : f = 0 と仮定して矛盾を導く
  intro hf

  have hcard_le_one : Fintype.card K ≤ 1 := by
    rw [hf, pow_zero] at hcard
    exact hcard.le
      -- Eq.le : a = b → a ≤ b

  have hsub : Subsingleton K := by
      -- Subsingleton : 任意の2つの元が等しい型を表す型クラス
    apply Fintype.card_le_one_iff_subsingleton.mp
      -- Fintype.card_le_one_iff_subsingleton : Fintype.card α ≤ 1 ↔ Subsingleton α
    exact hcard_le_one

  -- Subsingleton K より、0 = 1
  have hzero_eq_one : (0 : K) = 1 := by
    exact Subsingleton.elim 0 1

  -- しかし、体の公理より 0 ≠ 1
  have hzero_ne_one : (0 : K) ≠ 1 := by
    exact zero_ne_one

  -- 0 = 1 と 0 ≠ 1 は矛盾する
  apply hzero_ne_one
  exact hzero_eq_one

/--
標数 `p` で，ともに `p ^ f` 個の元を持つ2つの有限体 `K`, `L` は環同型である．
-/
noncomputable def finiteFieldsRingEquiv
    (L : Type*) [Field L] [Fintype L] [CharP L p]
    (hK : Fintype.card K = p ^ f)
    (hL : Fintype.card L = p ^ f) :
    K ≃+* L := by

  -- L に ZMod p 上の代数構造を入れる
  letI : Algebra (ZMod p) L := ZMod.algebra L p

  -- 位数の仮定から f ≠ 0 を導く
  have hf : f ≠ 0 := by
    exact finiteField_pow_exponent_ne_zero K p f hK

  -- 両者を同じ Frobenius 固定部分体に同型で写す
  exact
    (finiteFieldRingEquivFixedSubfield K p f hf hK).trans
      (finiteFieldRingEquivFixedSubfield L p f hf hL).symm

end FiniteFieldUniqueness

/--
同じ位数を持つ2つの有限体は環同型である．
-/
noncomputable def finiteFieldsRingEquiv_of_card_eq
    (K L : Type*)
    [Field K] [Fintype K]
    [Field L] [Fintype L]
    (hcard : Fintype.card K = Fintype.card L) :
    K ≃+* L := by

  -- K の標数を p とする
  let p : ℕ := ringChar K
  letI : CharP K p := ringChar.charP K

  -- 有限体の標数 p は素数
  have hp : Nat.Prime p :=
    finiteField_char_is_prime K p

  letI : Fact p.Prime := ⟨hp⟩

  -- K を ZMod p 上のベクトル空間とみなす
  letI : Algebra (ZMod p) K :=
    ZMod.algebra K p

  -- f を K の ZMod p 上の次元とする
  let f : ℕ := Module.finrank (ZMod p) K

  -- 定理1 (i)：K の位数は p ^ f
  have hK : Fintype.card K = p ^ f :=
    finiteField_card_eq_pow_finrank K p

  -- 位数が等しいので L の位数も p ^ f
  have hL : Fintype.card L = p ^ f := by
    calc
      Fintype.card L = Fintype.card K := hcard.symm
      _ = p ^ f := hK

  -- L の標数も p である
  letI : CharP L p :=
    charP_of_card_eq_prime_pow hL

  -- 先ほど証明した同型を利用
  exact finiteFieldsRingEquiv K p f L hK hL

end SerreNumberTheory
