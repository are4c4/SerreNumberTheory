import SerreNumberTheory.Chapter01.S010102MultiplicativeGroup

namespace SerreNumberTheory

open Finset
open scoped BigOperators

/-!
# 有限体上の方程式：べき乗和（S1.2.1）

K を q 個の元からなる有限体とする．
u を非負整数としたとき，S(X^u) = ∑ x ∈ K, x^u を求める．
Serre の最初の証明に従い，次の三つの場合に分ける．

1. u = 0
2. u > 0 かつ (q - 1) ∣ u
3. u > 0 かつ (q - 1) ∤ u

Mathlib のべき乗和の公式そのものは使用しない．
-/

section PowerSum

variable (K : Type*) [Field K] [Fintype K]
  -- K は有限体．q は Fintype.card K で表す．

/--
有限体 K のべき乗和 S(X^u) を定義する．
u = 0 のときは，x = 0 であっても x^0 = 1 とする．
-/
def powerSum (u : ℕ) : K :=
  ∑ x : K, x ^ u

-- （ u = 0 のとき，(x : K)^0 = 1 となることの確認 ）
example : (x : K) ^ (0 : ℕ) = 1 := by
  exact pow_zero x

-- （ u = 0 のとき，(0 : K)^0 = 1 となることの確認 ）
example : (0 : K) ^ (0 : ℕ) = 1 := by
  exact pow_zero (0 : K)


/-! ## 有限体の位数に関する基本的な性質 -/

/--
有限体 K の位数 q を K の元とみなすと，0 に等しい．
-/
theorem finiteField_card_cast_zero :
    (Fintype.card K : K) = 0 := by
      -- (Fintype.card K : ℕ) を K の元としている
  -- K の標数を p とする．
  let p := ringChar K
  letI : CharP K p := ringChar.charP K

  -- 前節の定理1：有限体の標数は素数．
  have hp : Nat.Prime p := by
    exact finiteField_char_is_prime K p
  letI : Fact p.Prime := ⟨hp⟩

  -- K を ZMod p 上のベクトル空間とみなす．
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let f := Module.finrank (ZMod p) K

  -- 前節の定理1：q = p^f．
  have hcard : Fintype.card K = p ^ f := by
    exact finiteField_card_eq_pow_finrank K p

  -- f ≠ 0 なので p は p^f を割り切る．
  have hdvd : p ∣ p ^ f := by
    -- 有限体の位数は 1 ではないので f ≠ 0．
    have hf : f ≠ 0 := by
      exact finiteField_pow_exponent_ne_zero K p f hcard
    exact dvd_pow_self p hf

  -- したがって p は q を割り切る．
  have hpq : p ∣ Fintype.card K := by
    rw [hcard]
    exact hdvd

  -- CharP.cast_eq_zero_iff : (n : K) = 0 ↔ p ∣ n．
  apply (CharP.cast_eq_zero_iff K p (Fintype.card K)).mpr
  exact hpq

/--
有限体 K の非零元 x について，(q - 1) ∣ u ならば x^u = 1．
-/
theorem finiteField_pow_eq_one_of_card_sub_one_dvd
    (u : ℕ) (x : K) (hx : x ≠ 0)
    (hd : (Fintype.card K - 1) ∣ u) :
    x ^ u = 1 := by
  classical

  -- 非零元 x を乗法群 Kˣ の元 a として扱う．
  let a : Kˣ := Units.mk0 x hx

  -- ラグランジュの定理：a^(q-1) = 1．
  have ha : a ^ (Fintype.card K - 1) = 1 := by
    -- 前節の結果：乗法群 Kˣ の位数は q - 1．
    have hcard : Fintype.card Kˣ = Fintype.card K - 1 := by
      calc
        Fintype.card Kˣ = Nat.card Kˣ := by
          exact Nat.card_eq_fintype_card.symm
        _ = Fintype.card K - 1 := by
          exact finiteField_units_card K
    rw [← hcard]
    exact pow_card_eq_one

  -- Kˣ での等式を K での等式に移す．
  have hxpow : x ^ (Fintype.card K - 1) = 1 := by
    have hval : (a ^ (Fintype.card K - 1) : Kˣ).val = (1 : Kˣ).val := by
      exact congrArg (fun b : Kˣ => b.val) ha
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    -- a.val = x は Units.mk0 の定義から成立する．
    change x ^ (Fintype.card K - 1) = 1 at hval
    exact hval

  -- q - 1 が u を割り切るので u = (q - 1) * k と書ける．
  obtain ⟨k, hk⟩ := hd

  calc
    x ^ u = x ^ ((Fintype.card K - 1) * k) := by
      rw [hk]
    _ = (x ^ (Fintype.card K - 1)) ^ k := by
      rw [pow_mul]
    _ = (1 : K) ^ k := by
      rw [hxpow]
    _ = 1 := by
      exact one_pow k


/-! ## 場合1：u = 0 -/

/--
u = 0 のとき，べき乗和は 0 に等しい．
-/
theorem powerSum_zero :
    powerSum K 0 = 0 := by
  unfold powerSum
  calc
    (∑ x : K, x ^ (0 : ℕ))
    _  = ∑ _x : K, (1 : K) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact pow_zero x
    -- q 個の 1 を足し合わせる．
    _ = (Fintype.card K : K) := by
      rw [
        Finset.sum_const,
        nsmul_eq_mul,
        mul_one,
        Finset.card_univ
      ]
    -- K の標数は p であり，q は p の正のべきだから 0 になる．
    _ = 0 := by
      exact finiteField_card_cast_zero K


/-! ## 場合2：u > 0 かつ (q - 1) ∣ u -/

theorem powerSum_eq_neg_one_of_dvd
    (u : ℕ) (hu : u ≠ 0)
    (hd : (Fintype.card K - 1) ∣ u) :
    powerSum K u = -1 := by
  classical

  -- A = K \ {0}：非零元全体の有限集合．
  let A : Finset K := (Finset.univ : Finset K).erase 0
  have hzero_mem : (0 : K) ∈ (Finset.univ : Finset K) := by
    exact Finset.mem_univ 0

  -- |A| = q - 1．
  have hcard : A.card = Fintype.card K - 1 := by
    change ((Finset.univ : Finset K).erase 0).card =
      (Finset.univ : Finset K).card - 1
        -- Finset.erase s a
          -- 有限集合 s から指定した元 a を取り除く
    exact Finset.card_erase_of_mem hzero_mem

  -- u ≠ 0 なので 0^u = 0．
  have hzero : (0 : K) ^ u = 0 := by
    exact zero_pow hu

  -- 0 の項を分離する．
  have hsplit : (∑ x ∈ A, x ^ u) + (0 : K) ^ u = powerSum K u := by
    change (∑ x ∈ (Finset.univ : Finset K).erase 0, x ^ u) +
      (0 : K) ^ u = ∑ x : K, x ^ u
    exact Finset.sum_erase_add Finset.univ (fun x : K => x ^ u) hzero_mem

  -- A の各元は非零なので x^u = 1．
  have hsum_ones : (∑ x ∈ A, x ^ u) = ∑ _x ∈ A, (1 : K) := by
    apply Finset.sum_congr rfl
    intro x hx
    change x ∈ (Finset.univ : Finset K).erase 0 at hx
    have hxne : x ≠ 0 := by
      exact (Finset.mem_erase.mp hx).1
    exact finiteField_pow_eq_one_of_card_sub_one_dvd K u x hxne hd

  -- q ≥ 1：自然数の引き算を K に移す際に必要．
  have hqpos : 0 < Fintype.card K := by
    exact Fintype.card_pos
  have hq : 1 ≤ Fintype.card K := by
    exact Nat.succ_le_of_lt hqpos

  calc
    powerSum K u = (∑ x ∈ A, x ^ u) + (0 : K) ^ u := by
      exact hsplit.symm
    _ = ∑ x ∈ A, x ^ u := by
      -- u ≠ 0 なので 0^u = 0．
      have hzero : (0 : K) ^ u = 0 := by
        exact zero_pow hu
      rw [hzero, add_zero]
    _ = ∑ _x ∈ A, (1 : K) := by
      exact hsum_ones
    _ = (A.card : K) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((Fintype.card K - 1 : ℕ) : K) := by
      rw [hcard]
    _ = (Fintype.card K : K) - 1 := by
      -- Nat.cast_sub : b ≤ a ならば ↑(a - b) = ↑a - ↑b．
      rw [Nat.cast_sub hq, Nat.cast_one]
    _ = -1 := by
      rw [finiteField_card_cast_zero K, zero_sub]

/-! ## 場合3：u > 0 かつ (q - 1) ∤ u -/

/--
(q - 1) ∤ u ならば，g^u ≠ 1 となる単元 g が存在する．
-/
theorem finiteField_exists_unit_pow_ne_one
    (u : ℕ) (hd : ¬ (Fintype.card K - 1) ∣ u) :
    ∃ g : Kˣ, g ^ u ≠ 1 := by
  classical
  letI : IsCyclic Kˣ := finiteField_units_isCyclic K

  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)

  refine ⟨g, ?_⟩
  intro h

  have hgord : orderOf g = Fintype.card K - 1 := by
    calc
      orderOf g = Nat.card Kˣ := by
        exact orderOf_eq_card_of_forall_mem_zpowers hg
      _ = Fintype.card K - 1 := by
        exact finiteField_units_card K

  have hdiv : Fintype.card K - 1 ∣ u := by
    rw [←hgord]
    exact orderOf_dvd_iff_pow_eq_one.mpr h

  exact hd hdiv

/--
(q - 1) ∤ u ならば，y^u ≠ 1 となる非零元 y が存在する．
-/
theorem finiteField_exists_nonzero_pow_ne_one
    (u : ℕ) (hd : ¬ (Fintype.card K - 1) ∣ u) :
    ∃ y : K, y ≠ 0 ∧ y ^ u ≠ 1 := by
  classical

  obtain ⟨g, hg⟩ :=
    finiteField_exists_unit_pow_ne_one K u hd

  refine ⟨(g : K), Units.ne_zero g, ?_⟩

  intro h
  apply hg
  apply Units.val_injective
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact h

theorem powerSum_eq_mul_powerSum
    (u : ℕ) (y : K) (hy : y ≠ 0) :
    powerSum K u = y ^ u * powerSum K u := by
  unfold powerSum

  have hbij : Function.Bijective (fun x : K => y * x) := by
    constructor
    · -- 単射性
      intro a b hab
      change y * a = y * b at hab
      calc
        a = y⁻¹ * (y * a) := by
          rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
        _ = y⁻¹ * (y * b) := by
          rw [hab]
        _ = b := by
          rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
    · -- 全射性
      intro z
      refine ⟨y⁻¹ * z, ?_⟩
      change y * (y⁻¹ * z) = z
      rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]

  have hsum :
      (∑ x : K, (y * x) ^ u) = ∑ x : K, x ^ u := by
    exact Function.Bijective.sum_comp hbij (fun x : K => x ^ u)

  calc
    (∑ x : K, x ^ u)
    _ = ∑ x : K, (y * x) ^ u := by
      exact hsum.symm
    _ = ∑ x : K, y ^ u * x ^ u := by
      apply Finset.sum_congr rfl
      intro x hx
      exact mul_pow y x u
    _ = y ^ u * (∑ x : K, x ^ u) := by
      rw [Finset.mul_sum]

/--
(q - 1) ∤ u ならば，べき乗和は 0 に等しい．
（u = 0 は必ず (q - 1) の倍数なので，この仮定から u > 0 も従う．）
-/
theorem powerSum_eq_zero_of_not_dvd
    (u : ℕ) (hd : ¬ (Fintype.card K - 1) ∣ u) :
    powerSum K u = 0 := by
  -- y ≠ 0 かつ y^u ≠ 1 となる元 y を取る．
  obtain ⟨y, hy, hyu⟩ :=
    finiteField_exists_nonzero_pow_ne_one K u hd

  -- S(X^u) = y^u * S(X^u)．
  have hsum : powerSum K u = y ^ u * powerSum K u := by
    exact powerSum_eq_mul_powerSum K u y hy

  -- (1 - y^u) * S(X^u) = 0．
  have hprod : (1 - y ^ u) * powerSum K u = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hsum

  -- 積が 0 ならば、少なくとも一方の因子が 0
  have hcases : 1 - y ^ u = 0 ∨ powerSum K u = 0 := by
    exact mul_eq_zero.mp hprod

  -- どちらが 0 であるかで場合分け
  rcases hcases with hleft | hright
  · -- 1 - y ^ u = 0 の場合
    -- y^u ≠ 1 なので，1 - y^u ≠ 0．
    have hne : (1 : K) - y ^ u ≠ 0 := by
      intro h
      have heq : (1 : K) = y ^ u := by
        exact sub_eq_zero.mp h
      exact hyu heq.symm
    have hfalse : False := by
      exact hne hleft
    exact False.elim hfalse
  · -- powerSum K u = 0 の場合
    exact hright


/-! ## 補題：べき乗和の公式 -/

/--
（S010201 補題）q 個の元を持つ有限体 K について，
S(X^u) は u > 0 かつ (q - 1) ∣ u ならば -1，その他の場合は 0．
-/
theorem finiteField_powerSum (u : ℕ) :
    powerSum K u =
      if 0 < u ∧ (Fintype.card K - 1) ∣ u then -1 else 0 := by
  by_cases hu : u = 0
  · -- 【場合1】u = 0．
    have hcond : ¬ (0 < u ∧ (Fintype.card K - 1) ∣ u) := by
      intro h
      have hune : u ≠ 0 := by
        exact ne_of_gt h.1
      exact hune hu
    rw [if_neg hcond, hu]
    exact powerSum_zero K

  · -- u ≠ 0 なので u > 0．
    have hupos : 0 < u := by
      exact Nat.pos_of_ne_zero hu
    by_cases hd : (Fintype.card K - 1) ∣ u
    · -- 【場合2】u > 0 かつ (q - 1) ∣ u．
      have hcond : 0 < u ∧ (Fintype.card K - 1) ∣ u := by
        constructor
        · exact hupos
        · exact hd
      rw [if_pos hcond]
      exact powerSum_eq_neg_one_of_dvd K u hu hd
    · -- 【場合3】u > 0 かつ (q - 1) ∤ u．
      have hcond : ¬ (0 < u ∧ (Fintype.card K - 1) ∣ u) := by
        intro h
        exact hd h.2
      rw [if_neg hcond]
      exact powerSum_eq_zero_of_not_dvd K u hd

end PowerSum

end SerreNumberTheory
