import SerreNumberTheory.Chapter01.S010201PowerSum

namespace SerreNumberTheory

open Finset
open scoped BigOperators

/-!
# 有限体上の方程式：Chevalley の定理（S1.2.2）

定理3（Chevalley–Warning）および系1・系2を形式化する．
変数は Fin n，多項式の添字は Fin m で表す．
前節のべき乗和を用い，Serre の証明に沿って議論する．
Mathlib の Chevalley–Warning の定理や有限体上の多項式の総和公式は使用しない．
-/

section ChevalleyWarning

variable (K : Type*) [Field K] [Fintype K]
variable (n : ℕ)
  -- K^n = Fin n → K：n 個の座標を持つ点の型．
  -- MvPolynomial (Fin n) K：K 上の n 変数多項式の型．

/-! ## 前節のべき乗和の応用 -/

/--
有限体 K の位数 q に対して q - 1 > 0 が成立する．
-/
theorem cw_card_sub_one_pos : 0 < Fintype.card K - 1 := by
  -- 体には異なる元 0 と 1 が存在するので q > 1．
  have hq : 1 < Fintype.card K := by
    exact Fintype.one_lt_card
  exact Nat.sub_pos_of_lt hq

/--
u < q - 1 ならば，べき乗和 S(X^u) は 0 である．
前節のべき乗和の公式を適用する．
-/
theorem powerSum_eq_zero_of_lt_card_sub_one
    (u : ℕ) (hu : u < Fintype.card K - 1) :
    powerSum K u = 0 := by
  -- u > 0 かつ (q - 1) ∣ u ならば q - 1 ≤ u となり矛盾する．
  have hcond : ¬ (0 < u ∧ (Fintype.card K - 1) ∣ u) := by
    intro h
    have hpos : 0 < u := by
      exact h.1
    have hdvd : (Fintype.card K - 1) ∣ u := by
      exact h.2
    have hle : Fintype.card K - 1 ≤ u := by
      exact Nat.le_of_dvd hpos hdvd
    exact (not_le_of_gt hu) hle
  rw [finiteField_powerSum K u]
  rw [if_neg hcond]

/-! ## 多変数多項式の総和 -/

/--
n 変数多項式 f の K^n 上での値の総和 S(f) を定義する．
-/
noncomputable def polynomialSum (f : MvPolynomial (Fin n) K) : K :=
  ∑ x : Fin n → K, MvPolynomial.eval x f

/--
単項式のべきの積の総和は，各座標のべき乗和の積に等しい．
すなわち Σ_{x∈K^n} Π_i x_i^(u_i) = Π_i S(X^(u_i))．
-/
theorem monomialPowerSum_eq_prod (u : Fin n → ℕ) :
    (∑ x : Fin n → K, ∏ i : Fin n, x i ^ u i) =
      ∏ i : Fin n, powerSum K (u i) := by
  unfold powerSum
  -- Fintype.prod_sum：和の積を，積の和に展開できる．
  symm
  exact Fintype.prod_sum (fun (i : Fin n) (a : K) => a ^ u i)

/--
指数の和が n * (q - 1) 未満なら，q - 1 未満の指数が少なくとも一つ存在する．
-/
theorem exists_exponent_lt_card_sub_one
    (u : Fin n → ℕ)
    (h : (∑ i : Fin n, u i) < n * (Fintype.card K - 1)) :
    ∃ i : Fin n, u i < Fintype.card K - 1 := by
  -- すべての指数が q - 1 以上であると仮定する．
  by_contra hnone
  have hle : ∀ i : Fin n, Fintype.card K - 1 ≤ u i := by
    intro i
    by_contra hi
    have hlt : u i < Fintype.card K - 1 := by
      exact lt_of_not_ge hi
    apply hnone
    exact ⟨i, hlt⟩
  -- 各項が q - 1 以上なので，その和は n * (q - 1) 以上となる．
  have hsum : n * (Fintype.card K - 1) ≤ ∑ i : Fin n, u i := by
    calc
      n * (Fintype.card K - 1) =
          ∑ _i : Fin n, (Fintype.card K - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      _ ≤ ∑ i : Fin n, u i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hle i
  exact (not_le_of_gt h) hsum

/--
指数の和が n * (q - 1) 未満の単項式の値の総和は 0 である．
-/
theorem monomialPowerSum_eq_zero
    (u : Fin n → ℕ)
    (h : (∑ i : Fin n, u i) < n * (Fintype.card K - 1)) :
    (∑ x : Fin n → K, ∏ i : Fin n, x i ^ u i) = 0 := by
  -- 少なくとも一つの指数 u_i は q - 1 未満である．
  obtain ⟨i, hi⟩ := exists_exponent_lt_card_sub_one K n u h
  have hzero : powerSum K (u i) = 0 := by
    exact powerSum_eq_zero_of_lt_card_sub_one K (u i) hi
  -- 多変数の総和を，各座標のべき乗和の積に変換する．
  rw [monomialPowerSum_eq_prod K n u]
  -- 積の因子に 0 があるため，積全体も 0 となる．
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact hzero

/--
多項式 f に現れる単項式 X^u の指数の和は f の総次数以下である．
-/
theorem exponent_sum_le_totalDegree
    (f : MvPolynomial (Fin n) K) (u : Fin n →₀ ℕ)
    (hu : u ∈ f.support) :
    (∑ i : Fin n, u i) ≤ f.totalDegree := by
  -- Finsupp.sum は非零の指数だけを足す．
  have h : u.sum (fun _i e => e) ≤ f.totalDegree := by
    exact MvPolynomial.le_totalDegree hu
  -- 指数が 0 の座標を加えても和は変わらない．
  have heq : u.sum (fun _i e => e) = ∑ i : Fin n, u i := by
    apply Finsupp.sum_fintype
    intro i
    rfl
  rw [heq] at h
  exact h

/--
総次数が n * (q - 1) 未満の多項式 f について S(f) = 0 である．
各単項式の値の総和が 0 となることを用いる．
-/
theorem polynomialSum_eq_zero_of_totalDegree_lt
    (f : MvPolynomial (Fin n) K)
    (hf : f.totalDegree < n * (Fintype.card K - 1)) :
    polynomialSum K n f = 0 := by
  classical
  unfold polynomialSum
  calc
    (∑ x : Fin n → K, MvPolynomial.eval x f) =
        ∑ x : Fin n → K,
          ∑ u ∈ f.support, f.coeff u * ∏ i : Fin n, x i ^ u i := by
      -- eval_eq'：多項式の値は各単項式の値の和である．
      apply Finset.sum_congr rfl
      intro x hx
      exact MvPolynomial.eval_eq' x f
    _ = ∑ u ∈ f.support,
          ∑ x : Fin n → K, f.coeff u * ∏ i : Fin n, x i ^ u i := by
      -- 点 x に関する和と単項式 u に関する和の順序を交換する．
      rw [Finset.sum_comm]
    _ = ∑ u ∈ f.support,
          f.coeff u * (∑ x : Fin n → K, ∏ i : Fin n, x i ^ u i) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
    _ = 0 := by
      -- 各単項式の総和が 0 になることを示す．
      apply Finset.sum_eq_zero
      intro u hu
      have hle : (∑ i : Fin n, u i) ≤ f.totalDegree := by
        exact exponent_sum_le_totalDegree K n f u hu
      have hlt : (∑ i : Fin n, u i) < n * (Fintype.card K - 1) := by
        exact lt_of_le_of_lt hle hf
      have hzero : (∑ x : Fin n → K, ∏ i : Fin n, x i ^ u i) = 0 := by
        exact monomialPowerSum_eq_zero K n (fun i => u i) hlt
      rw [hzero, mul_zero]

/-! ## 共通零点集合 V と特性多項式 P -/

variable (m : ℕ)
  -- f : Fin m → MvPolynomial (Fin n) K は m 個の多項式の族．

/--
f_α の共通零点全体 V を有限集合として定義する．
-/
noncomputable def commonZeros (f : Fin m → MvPolynomial (Fin n) K) :
    Finset (Fin n → K) := by
  classical
  exact Finset.univ.filter (fun x => ∀ a : Fin m, MvPolynomial.eval x (f a) = 0)

/--
x が V に属することと，全ての f_α(x) が 0 であることは同値である．
-/
@[simp]
theorem mem_commonZeros (f : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → K) :
    x ∈ commonZeros K n m f ↔ ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 := by
  classical
  simp [commonZeros]

/--
Serre の証明で用いる多項式 P = Π_α (1 - f_α^(q-1)) を定義する．
-/
noncomputable def indicatorPolynomial (f : Fin m → MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K :=
  ∏ a : Fin m, (1 - (f a) ^ (Fintype.card K - 1))

/--
x ∈ V ならば P(x) = 1 である．
-/
theorem indicatorPolynomial_eval_eq_one
    (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K)
    (hx : x ∈ commonZeros K n m f) :
    MvPolynomial.eval x (indicatorPolynomial K n m f) = 1 := by
  classical
  have hroot : ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 := by
    exact (mem_commonZeros K n m f x).mp hx
  have hqne : Fintype.card K - 1 ≠ 0 := by
    exact ne_of_gt (cw_card_sub_one_pos K)
  unfold indicatorPolynomial
  -- 多項式の評価写像は積を保つ．
  rw [MvPolynomial.eval_prod]
  calc
    (∏ a : Fin m, MvPolynomial.eval x (1 - f a ^ (Fintype.card K - 1))) =
        ∏ _a : Fin m, (1 : K) := by
      apply Finset.prod_congr rfl
      intro a ha
      rw [MvPolynomial.eval_sub, map_one, MvPolynomial.eval_pow]
      rw [hroot a, zero_pow hqne, sub_zero]
    _ = 1 := by
      simp

/--
x ∉ V ならば P(x) = 0 である．
-/
theorem indicatorPolynomial_eval_eq_zero
    (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K)
    (hx : x ∉ commonZeros K n m f) :
    MvPolynomial.eval x (indicatorPolynomial K n m f) = 0 := by
  classical
  -- 共通零点でないので，f_a(x) ≠ 0 となる添字 a がある．
  have hex : ∃ a : Fin m, MvPolynomial.eval x (f a) ≠ 0 := by
    by_contra hnone
    apply hx
    apply (mem_commonZeros K n m f x).mpr
    intro a
    by_contra ha
    apply hnone
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex
  -- 前節の結果：非零元を q - 1 乗すると 1 になる．
  have hpow : (MvPolynomial.eval x (f a)) ^ (Fintype.card K - 1) = 1 := by
    apply finiteField_pow_eq_one_of_card_sub_one_dvd K (Fintype.card K - 1)
      (MvPolynomial.eval x (f a)) ha
    exact dvd_rfl
  -- 積の a 番目の因子は 0 である．
  unfold indicatorPolynomial
  rw [MvPolynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  rw [MvPolynomial.eval_sub, map_one, MvPolynomial.eval_pow]
  rw [hpow, sub_self]

open scoped Classical in
/--
P の評価値は V の特性関数と一致する．
-/
theorem indicatorPolynomial_eval
    (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K) :
    MvPolynomial.eval x (indicatorPolynomial K n m f) =
      if x ∈ commonZeros K n m f then 1 else 0 := by
  by_cases hx : x ∈ commonZeros K n m f
  · rw [if_pos hx]
    exact indicatorPolynomial_eval_eq_one K n m f x hx
  · rw [if_neg hx]
    exact indicatorPolynomial_eval_eq_zero K n m f x hx

/--
S(P) は共通零点の個数 |V| を K の元として解釈したものに等しい．
-/
theorem polynomialSum_indicatorPolynomial
    (f : Fin m → MvPolynomial (Fin n) K) :
    polynomialSum K n (indicatorPolynomial K n m f) =
      ((commonZeros K n m f).card : K) := by
  classical
  unfold polynomialSum
  calc
    (∑ x : Fin n → K, MvPolynomial.eval x (indicatorPolynomial K n m f)) =
        ∑ x : Fin n → K, if x ∈ commonZeros K n m f then (1 : K) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact indicatorPolynomial_eval K n m f x
    _ = ((commonZeros K n m f).card : K) := by
      -- V に属することは全ての多項式の値が 0 となることと同値．
      have hsum : (∑ x : Fin n → K,
          if x ∈ commonZeros K n m f then (1 : K) else 0) =
          ∑ x : Fin n → K,
            if ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 then (1 : K) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hxmem : x ∈ commonZeros K n m f
        · have hxroot : ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 := by
            exact (mem_commonZeros K n m f x).mp hxmem
          rw [if_pos hxmem, if_pos hxroot]
        · have hxroot : ¬ (∀ a : Fin m, MvPolynomial.eval x (f a) = 0) := by
            intro h
            apply hxmem
            exact (mem_commonZeros K n m f x).mpr h
          rw [if_neg hxmem, if_neg hxroot]
      rw [hsum]
      -- natCast_card_filter：条件を満たす元の個数は 0,1 の和である．
      unfold commonZeros
      exact (Finset.natCast_card_filter
        (R := K) (fun x : Fin n → K => ∀ a : Fin m, MvPolynomial.eval x (f a) = 0)
        Finset.univ).symm

/-! ## 特性多項式 P の総次数 -/

/--
各因子 1 - f^(q-1) の総次数は (q-1) * deg(f) 以下である．
-/
theorem indicatorFactor_totalDegree_le (f : MvPolynomial (Fin n) K) :
    (1 - f ^ (Fintype.card K - 1)).totalDegree ≤
      (Fintype.card K - 1) * f.totalDegree := by
  calc
    (1 - f ^ (Fintype.card K - 1)).totalDegree ≤
        max (1 : MvPolynomial (Fin n) K).totalDegree
          (f ^ (Fintype.card K - 1)).totalDegree := by
      exact MvPolynomial.totalDegree_sub _ _
    _ = (f ^ (Fintype.card K - 1)).totalDegree := by
      rw [MvPolynomial.totalDegree_one, zero_max]
    _ ≤ (Fintype.card K - 1) * f.totalDegree := by
      exact MvPolynomial.totalDegree_pow f (Fintype.card K - 1)

/--
P の総次数は (q-1) * Σ_α deg(f_α) 以下である．
-/
theorem indicatorPolynomial_totalDegree_le
    (f : Fin m → MvPolynomial (Fin n) K) :
    (indicatorPolynomial K n m f).totalDegree ≤
      (Fintype.card K - 1) * (∑ a : Fin m, (f a).totalDegree) := by
  classical
  unfold indicatorPolynomial
  calc
    (∏ a : Fin m, (1 - f a ^ (Fintype.card K - 1))).totalDegree ≤
        ∑ a : Fin m, (1 - f a ^ (Fintype.card K - 1)).totalDegree := by
      exact MvPolynomial.totalDegree_finsetProd Finset.univ
        (fun a => 1 - f a ^ (Fintype.card K - 1))
    _ ≤ ∑ a : Fin m, (Fintype.card K - 1) * (f a).totalDegree := by
      apply Finset.sum_le_sum
      intro a ha
      exact indicatorFactor_totalDegree_le K n (f a)
    _ = (Fintype.card K - 1) * (∑ a : Fin m, (f a).totalDegree) := by
      rw [Finset.mul_sum]

/--
Σ_α deg(f_α) < n ならば deg(P) < n * (q-1) である．
-/
theorem indicatorPolynomial_totalDegree_lt
    (f : Fin m → MvPolynomial (Fin n) K)
    (hdeg : (∑ a : Fin m, (f a).totalDegree) < n) :
    (indicatorPolynomial K n m f).totalDegree < n * (Fintype.card K - 1) := by
  have hq : 0 < Fintype.card K - 1 := by
    exact cw_card_sub_one_pos K
  calc
    (indicatorPolynomial K n m f).totalDegree ≤
        (Fintype.card K - 1) * (∑ a : Fin m, (f a).totalDegree) := by
      exact indicatorPolynomial_totalDegree_le K n m f
    _ < (Fintype.card K - 1) * n := by
      exact Nat.mul_lt_mul_of_pos_left hdeg hq
    _ = n * (Fintype.card K - 1) := by
      exact Nat.mul_comm _ _

/-! ## 定理3：Chevalley–Warning の定理 -/

/--
（S010202 定理3）標数 p の有限体 K 上で Σ deg(f_α) < n なら p ∣ |V|．
-/
theorem chevalleyWarning
    (p : ℕ) [CharP K p]
    (f : Fin m → MvPolynomial (Fin n) K)
    (hdeg : (∑ a : Fin m, (f a).totalDegree) < n) :
    p ∣ (commonZeros K n m f).card := by
  let P := indicatorPolynomial K n m f
  -- 【1】P の総次数は n * (q - 1) 未満．
  have hPdeg : P.totalDegree < n * (Fintype.card K - 1) := by
    exact indicatorPolynomial_totalDegree_lt K n m f hdeg
  -- 【2】よって S(P) = 0．
  have hS : polynomialSum K n P = 0 := by
    exact polynomialSum_eq_zero_of_totalDegree_lt K n P hPdeg
  -- 【3】S(P) = |V|（K の元としての等式）．
  have hcard : polynomialSum K n P = ((commonZeros K n m f).card : K) := by
    exact polynomialSum_indicatorPolynomial K n m f
  have hcast : ((commonZeros K n m f).card : K) = 0 := by
    calc
      ((commonZeros K n m f).card : K) = polynomialSum K n P := by
        exact hcard.symm
      _ = 0 := by
        exact hS
  -- 【4】標数の定義より，p は |V| を割り切る．
  apply (CharP.cast_eq_zero_iff K p (commonZeros K n m f).card).mp
  exact hcast

/-! ## 系1：原点以外の共通零点 -/

/--
（S010202 系1）Σ deg(f_α) < n かつ全ての f_α(0) = 0 なら，
原点でない共通零点が存在する．
-/
theorem exists_nonzero_commonZero
    (f : Fin m → MvPolynomial (Fin n) K)
    (hdeg : (∑ a : Fin m, (f a).totalDegree) < n)
    (hzero : ∀ a : Fin m, MvPolynomial.eval (0 : Fin n → K) (f a) = 0) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 := by
  classical
  let p := ringChar K
  letI : CharP K p := ringChar.charP K
  have hp : Nat.Prime p := by
    exact finiteField_char_is_prime K p
  have hdvd : p ∣ (commonZeros K n m f).card := by
    exact chevalleyWarning K n m p f hdeg
  -- 原点は共通零点である．
  have hmem : (0 : Fin n → K) ∈ commonZeros K n m f := by
    exact (mem_commonZeros K n m f 0).mpr hzero
  -- 原点以外に共通零点がないと仮定する．
  by_contra hnone
  have hall : ∀ x ∈ commonZeros K n m f, x = 0 := by
    intro x hx
    by_contra hxne
    have hroot : ∀ a : Fin m, MvPolynomial.eval x (f a) = 0 := by
      exact (mem_commonZeros K n m f x).mp hx
    apply hnone
    exact ⟨x, hxne, hroot⟩
  -- V = {0} を集合の両方向の包含関係から示す．
  have hV : commonZeros K n m f = {(0 : Fin n → K)} := by
    ext x
    constructor
    · intro hx
      apply Finset.mem_singleton.mpr
      exact hall x hx
    · intro hx
      have hxzero : x = 0 := by
        exact Finset.mem_singleton.mp hx
      rw [hxzero]
      exact hmem
  have hcard : (commonZeros K n m f).card = 1 := by
    rw [hV, Finset.card_singleton]
  -- p ∣ |V| = 1 となるが，p は素数なので矛盾する．
  rw [hcard] at hdvd
  have hpone : p = 1 := by
    exact Nat.dvd_one.mp hdvd
  exact hp.ne_one hpone

/-! ## 系2：二次形式の非自明な零点 -/

/--
（S010202 系2）3 個以上の変数を持つ有限体上の二次形式は
非自明な零点を持つ．二次形式は次数 2 の斉次多項式として表す．
-/
theorem quadraticForm_exists_nonzero_zero
    (f : MvPolynomial (Fin n) K)
    (hn : 3 ≤ n) (hf : f.IsHomogeneous 2) :
    ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by

  -- 【1】二次形式の総次数は 2 以下である．
  -- （零多項式も含む．）
  have hdeg : f.totalDegree ≤ 2 := by
    exact hf.totalDegree_le

  -- n ≥ 3 なので 2 < n．
  have htwo : 2 < n := by
    exact lt_of_lt_of_le (by decide : 2 < 3) hn

  -- したがって f の総次数は n 未満である．
  have hlt : f.totalDegree < n := by
    exact lt_of_le_of_lt hdeg htwo

  -- 【2】二次斉次多項式は原点で 0 になる．
  have hzero : MvPolynomial.eval (0 : Fin n → K) f = 0 := by

    -- 原点での評価値は定数項に等しい．
    rw [MvPolynomial.eval_zero]
      -- MvPolynomial.eval_zero :
      -- 原点での評価写像は定数項を取り出す写像に等しい．

    -- 定数項は，すべての指数が 0 である単項式の係数．
    change MvPolynomial.coeff (0 : Fin n →₀ ℕ) f = 0

    -- 定数項の係数が 0 でないと仮定する．
    by_contra hcoeff

    -- f は次数 2 の斉次多項式なので，
    -- 係数が非零である単項式の次数は 2 である．
    have hdegree :
        Finsupp.weight (1 : Fin n → ℕ)
          (0 : Fin n →₀ ℕ) = 2 := by
      exact hf hcoeff
        -- Finsupp.weight 1 :
        -- 単項式の指数の和（単項式の次数）を求める．

    -- しかし定数項の次数は 0 なので，
    -- 0 = 2 となり矛盾する．
    simp at hdegree

  -- 【3】系1を多項式が1個の場合に適用する．

  -- f のみからなる多項式族 F を定義する．
  let F : Fin 1 → MvPolynomial (Fin n) K :=
    fun _ => f

  -- F に属する多項式の総次数の和は n 未満である．
  have hFdeg : (∑ a : Fin 1, (F a).totalDegree) < n := by
    rw [Fin.sum_univ_one]
      -- Fin.sum_univ_one :
      -- 添字が1個しかない場合，総和はその項に等しい．
    change f.totalDegree < n
    exact hlt

  -- F に属するすべての多項式は原点で 0 になる．
  have hFzero : ∀ a : Fin 1,
      MvPolynomial.eval (0 : Fin n → K) (F a) = 0 := by
    intro a
    change MvPolynomial.eval (0 : Fin n → K) f = 0
    exact hzero

  -- 系1より，原点以外の共通零点 x が存在する．
  obtain ⟨x, hxne, hxroot⟩ :=
    exists_nonzero_commonZero K n 1 F hFdeg hFzero

  -- 【4】x は f の非自明な零点である．
  refine ⟨x, ?_, ?_⟩

  · -- x ≠ 0．
    exact hxne

  · -- f(x) = 0．
    have hx : MvPolynomial.eval x (F 0) = 0 := by
      exact hxroot 0

    change MvPolynomial.eval x f = 0 at hx
    exact hx

end ChevalleyWarning

end SerreNumberTheory
