import SerreNumberTheory.Chapter01.S010302LegendreSymbol

namespace SerreNumberTheory

open Finset
open scoped BigOperators

/-!
# 平方剰余の相互法則（S1.3.3）

Serre の Gauss 和による証明を形式化する．
補題1：y² = (-1)^ε(l) * l．
補題2：y^(p-1) = (p/l)．
定理6： (l/p) = (p/l) * (-1)^(ε(l)*ε(p))．
Mathlib の Gauss 和の評価公式・平方剰余の相互法則は使わない．
-/

section Preparations

variable (l : ℕ) [Fact l.Prime]

/-- 素体における 1 の Legendre 記号． -/
theorem serre_qr_symbol_one : serreLegendreSymbol l 1 = 1 := by
  simpa only [serreLegendreInt, Int.cast_one] using serreLegendre_one l

/-- 非零元の Legendre 記号は 1 または -1． -/
theorem serre_qr_symbol_sign (x : ZMod l) (hx : x ≠ 0) :
    serreLegendreSymbol l x = 1 ∨ serreLegendreSymbol l x = -1 := by
  unfold serreLegendreSymbol
  rw [if_neg hx]
  by_cases h : x ^ ((l - 1) / 2) = 1
  · rw [if_pos h]
    exact Or.inl rfl
  · rw [if_neg h]
    exact Or.inr rfl

/-- 非零元の Legendre 記号の平方は 1． -/
theorem serre_qr_symbol_sq (x : ZMod l) (hx : x ≠ 0) :
    serreLegendreSymbol l x ^ 2 = 1 := by
  rcases serre_qr_symbol_sign l x hx with h | h
  · rw [h, one_pow]
  · rw [h] <;> norm_num

/-- 逆元の Legendre 記号は元の Legendre 記号に等しい． -/
theorem serre_qr_symbol_inv (hl2 : l ≠ 2) (x : ZMod l) (hx : x ≠ 0) :
    serreLegendreSymbol l x⁻¹ = serreLegendreSymbol l x := by
  have hprod : serreLegendreSymbol l x * serreLegendreSymbol l x⁻¹ = 1 := by
    rw [← serreLegendreSymbol_mul l hl2, mul_inv_cancel₀ hx]
    exact serre_qr_symbol_one l
  rcases serre_qr_symbol_sign l x hx with h | h
  · rw [h] at hprod ⊢
    rw [one_mul] at hprod
    exact hprod
  · rw [h] at hprod ⊢
    rw [neg_one_mul] at hprod
    omega

/-- 素体上における -1 の Legendre 記号（定理5(ii)）． -/
theorem serre_qr_symbol_neg_one (hl2 : l ≠ 2) :
    serreLegendreSymbol l (-1) = (-1 : ℤ) ^ serreEpsilon l := by
  simpa only [serreLegendreInt, Int.cast_neg, Int.cast_one] using
    serreLegendre_neg_one l hl2

/-- 非零元を掛ける写像は全単射である． -/
theorem serre_qr_mul_bijective {K : Type*} [Field K] [Fintype K]
    (a : K) (ha : a ≠ 0) : Function.Bijective (fun x : K => a * x) := by
  have hi : Function.Injective (fun x : K => a * x) := by
    intro x y h
    exact mul_left_cancel₀ ha h
  constructor
  · exact hi
  · exact Finite.surjective_of_injective hi

/-- Legendre 記号の全元にわたる整数値の総和は 0．
巡回性から記号が -1 の元を取り，その元による乗法で添字を置換する． -/
theorem serre_qr_symbol_sum_zero (hl2 : l ≠ 2) :
    (∑ x : ZMod l, serreLegendreSymbol l x) = 0 := by
  have hd : ¬ (Fintype.card (ZMod l) - 1) ∣ ((Fintype.card (ZMod l) - 1) / 2) := by
    exact half_card_sub_one_not_dvd (ZMod l) l hl2
  obtain ⟨a, ha, hap⟩ := finiteField_exists_nonzero_pow_ne_one (ZMod l)
    ((Fintype.card (ZMod l) - 1) / 2) hd
  rw [ZMod.card] at hap
  have hsign : serreLegendreSymbol l a = -1 := by
    unfold serreLegendreSymbol
    rw [if_neg ha, if_neg hap]
  have hbij : Function.Bijective (fun x : ZMod l => a * x) := by
    exact serre_qr_mul_bijective a ha
  have hsum : (∑ x : ZMod l, serreLegendreSymbol l (a * x)) =
      ∑ x : ZMod l, serreLegendreSymbol l x := by
    exact hbij.sum_comp (serreLegendreSymbol l)
  have hneg : (∑ x : ZMod l, serreLegendreSymbol l (a * x)) =
      -(∑ x : ZMod l, serreLegendreSymbol l x) := by
    calc
      (∑ x : ZMod l, serreLegendreSymbol l (a * x)) =
          ∑ x : ZMod l, (-1 : ℤ) * serreLegendreSymbol l x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [serreLegendreSymbol_mul l hl2, hsign]
      _ = (-1 : ℤ) * (∑ x : ZMod l, serreLegendreSymbol l x) := by
        rw [Finset.mul_sum]
      _ = _ := by rw [neg_one_mul]
  omega

/-- 相異なる素数 p,l に対して p は l で割り切れない． -/
theorem serre_qr_prime_not_dvd (p : ℕ) [Fact p.Prime] (h : l ≠ p) : ¬ l ∣ p := by
  intro hd
  have hp : Nat.Prime p := Fact.out
  have hl : Nat.Prime l := Fact.out
  rcases (Nat.dvd_prime hp).mp hd with h1 | heq
  · exact hl.ne_one h1
  · exact h heq

/-- 相異なる素数の一方は他方を法とする素体で非零． -/
theorem serre_qr_prime_cast_ne_zero (p : ℕ) [Fact p.Prime] (h : l ≠ p) :
    (p : ZMod l) ≠ 0 := by
  intro hz
  have hd : l ∣ p := (CharP.cast_eq_zero_iff (ZMod l) l p).mp hz
  exact serre_qr_prime_not_dvd l p h hd

end Preparations

section GaussSum

variable (l : ℕ) [Fact l.Prime]
variable {L : Type*} [Field L]

/-- w^l=1 のとき，x∈F_l に対する w^x を最小非負代表元で定義する． -/
def serreRootPower (w : L) (x : ZMod l) : L := w ^ x.val

/-- 指数の加法に関して w^(x+z)=w^x*w^z が成り立つ． -/
theorem serreRootPower_add (w : L) (hw : w ^ l = 1) (x z : ZMod l) :
    serreRootPower l w (x + z) = serreRootPower l w x * serreRootPower l w z := by
  unfold serreRootPower
  rw [ZMod.val_add]
  calc
    w ^ ((x.val + z.val) % l) = w ^ (x.val + z.val) := by
      exact (serre_pow_eq_pow_mod w l (x.val + z.val) hw).symm
    _ = w ^ x.val * w ^ z.val := by exact pow_add w _ _

/-- w^(x*p)=(w^x)^p．自然数 p を指数と素体の元の双方で用いる． -/
theorem serreRootPower_mul_nat (w : L) (hw : w ^ l = 1) (x : ZMod l) (p : ℕ) :
    serreRootPower l w ((p : ZMod l) * x) = (serreRootPower l w x) ^ p := by
  unfold serreRootPower
  rw [ZMod.val_mul, ZMod.val_natCast, ← pow_mul]
  have hm : ((p % l) * x.val) % l = (x.val * p) % l := by
    have hx : x.val % l = x.val := by
      exact Nat.mod_eq_of_lt (ZMod.val_lt x)
    calc
      ((p % l) * x.val) % l = (p * x.val) % l := by
        have hmod : (p * x.val) % l = ((p % l) * x.val) % l := by
          simpa only [hx] using Nat.mul_mod p x.val l
        exact hmod.symm
      _ = (x.val * p) % l := by rw [Nat.mul_comm p x.val]
  rw [hm]
  exact (serre_pow_eq_pow_mod w l (x.val * p) hw).symm

/-- w^0=1． -/
theorem serreRootPower_zero (w : L) : serreRootPower l w 0 = 1 := by
  simp [serreRootPower]

/-- w^1=w（l は素数なので l>1）． -/
theorem serreRootPower_one (w : L) : serreRootPower l w 1 = w := by
  have hl : Nat.Prime l := Fact.out
  unfold serreRootPower
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl.one_lt, pow_one]

/-- Gauss 和 y = Σ_x (x/l) w^x．係数は整数から L に移す． -/
noncomputable def serreGaussSum (w : L) : L :=
  ∑ x : ZMod l, (serreLegendreSymbol l x : L) * serreRootPower l w x

/-- 原始 l 乗根のすべての冪の和は 0．
教科書では X^l-1 の係数を比較しているが，ここでは同じ和を
添字 x↦x+1 で置換し，w≠1 を用いて示す． -/
theorem serreRootPower_sum_zero (w : L) (hw : IsPrimitiveRoot w l) :
    (∑ x : ZMod l, serreRootPower l w x) = 0 := by
  have hl : Nat.Prime l := Fact.out
  have hwne : w ≠ 1 := by
    intro h
    have hp : w ^ (1 : ℕ) = 1 := by rw [h, one_pow]
    have hd : l ∣ 1 := hw.dvd_of_pow_eq_one 1 hp
    exact hl.ne_one (Nat.dvd_one.mp hd)
  let e : ZMod l ≃ ZMod l := {
    toFun := fun x => x + 1
    invFun := fun x => x - 1
    left_inv := by intro x; exact add_sub_cancel_right x 1
    right_inv := by intro x; exact sub_add_cancel x 1 }
  have hsum : (∑ x : ZMod l, serreRootPower l w (x + 1)) =
      ∑ x : ZMod l, serreRootPower l w x := by
    exact Equiv.sum_comp e (serreRootPower l w)
  have hmul : (∑ x : ZMod l, serreRootPower l w (x + 1)) =
      (∑ x : ZMod l, serreRootPower l w x) * w := by
    calc
      (∑ x : ZMod l, serreRootPower l w (x + 1)) =
          ∑ x : ZMod l, serreRootPower l w x * w := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [serreRootPower_add l w hw.pow_eq_one, serreRootPower_one l]
      _ = _ := by rw [Finset.sum_mul]
  have hz : (∑ x : ZMod l, serreRootPower l w x) * (w - 1) = 0 := by
    rw [mul_sub, mul_one, ← hmul, hsum, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact h
  · exact (hwne (sub_eq_zero.mp h)).elim

/-- Gauss 和の二重和を u=t+z で置換したときの整数係数． -/
noncomputable def serreGaussCoefficient (u : ZMod l) : ℤ :=
  ∑ t : ZMod l, serreLegendreSymbol l (t * (u - t))

/-- 教科書の C_u = Σ_{t≠0} ((1-u*t⁻¹)/l)． -/
noncomputable def serreGaussC (u : ZMod l) : ℤ :=
  ∑ t ∈ (Finset.univ : Finset (ZMod l)).erase 0,
    serreLegendreSymbol l (1 - u * t⁻¹)

/-- t≠0 なら t(u-t)=(-t²)(1-u*t⁻¹)． -/
theorem serre_qr_factor (u t : ZMod l) (ht : t ≠ 0) :
    t * (u - t) = (-(t ^ 2)) * (1 - u * t⁻¹) := by
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  calc
    t * (u - t) = -(t ^ 2) + t * u := by ring
    _ = -(t ^ 2) + t * u * (t * t⁻¹) := by rw [hinv, mul_one]
    _ = _ := by ring

/-- 非零 t について χ(t(u-t))=χ(-1)χ(1-u*t⁻¹)． -/
theorem serreGaussCoefficient_term (hl2 : l ≠ 2) (u t : ZMod l) (ht : t ≠ 0) :
    serreLegendreSymbol l (t * (u - t)) =
      serreLegendreSymbol l (-1) * serreLegendreSymbol l (1 - u * t⁻¹) := by
  rw [serre_qr_factor l u t ht, serreLegendreSymbol_mul l hl2]
  have hsq : serreLegendreSymbol l (t ^ 2) = 1 := by
    rw [pow_two, serreLegendreSymbol_mul l hl2, ← pow_two]
    exact serre_qr_symbol_sq l t ht
  have hneg : serreLegendreSymbol l (-(t ^ 2)) = serreLegendreSymbol l (-1) := by
    rw [← neg_one_mul, serreLegendreSymbol_mul l hl2, hsq, mul_one]
  rw [hneg]

/-- 二重和の係数は χ(-1)C_u に等しい．t=0 の項は 0． -/
theorem serreGaussCoefficient_eq (hl2 : l ≠ 2) (u : ZMod l) :
    serreGaussCoefficient l u = serreLegendreSymbol l (-1) * serreGaussC l u := by
  classical
  let s := (Finset.univ : Finset (ZMod l)).erase 0
  have hsplit : (∑ t ∈ s, serreLegendreSymbol l (t * (u - t))) +
      serreLegendreSymbol l (0 * (u - 0)) = serreGaussCoefficient l u := by
    exact Finset.sum_erase_add Finset.univ (fun t : ZMod l =>
      serreLegendreSymbol l (t * (u - t))) (Finset.mem_univ 0)
  rw [zero_mul, serreLegendreSymbol_zero, add_zero] at hsplit
  calc
    serreGaussCoefficient l u = ∑ t ∈ s, serreLegendreSymbol l (t * (u - t)) := hsplit.symm
    _ = ∑ t ∈ s, serreLegendreSymbol l (-1) * serreLegendreSymbol l (1 - u * t⁻¹) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htne : t ≠ 0 := (Finset.mem_erase.mp ht).1
      exact serreGaussCoefficient_term l hl2 u t htne
    _ = _ := by unfold serreGaussC; rw [Finset.mul_sum]

/-- u=0 の場合 C_0=l-1． -/
theorem serreGaussC_zero : serreGaussC l 0 = (l : ℤ) - 1 := by
  classical
  let s := (Finset.univ : Finset (ZMod l)).erase 0
  have hc : s.card = l - 1 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hl : Nat.Prime l := Fact.out
  calc
    serreGaussC l 0 = ∑ _t ∈ s, (1 : ℤ) := by
      unfold serreGaussC
      apply Finset.sum_congr rfl
      intro t ht
      rw [zero_mul, sub_zero, serre_qr_symbol_one l]
    _ = (s.card : ℤ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((l - 1 : ℕ) : ℤ) := by rw [hc]
    _ = (l : ℤ) - 1 := by exact Nat.cast_sub hl.one_lt.le

/-- u≠0 なら t↦1-u*t⁻¹ は素体全体の全単射．0 は 1 に移る． -/
theorem serreGaussC_bijective (u : ZMod l) (hu : u ≠ 0) :
    Function.Bijective (fun t : ZMod l => 1 - u * t⁻¹) := by
  have hi : Function.Injective (fun t : ZMod l => 1 - u * t⁻¹) := by
    intro a b h
    have hmul : u * a⁻¹ = u * b⁻¹ := by
      -- 1 - A = 1 - B から A = B．
      change 1 - u * a⁻¹ = 1 - u * b⁻¹ at h
      calc
        u * a⁻¹ = 1 - (1 - u * a⁻¹) := by ring
        _ = 1 - (1 - u * b⁻¹) := by rw [h]
        _ = u * b⁻¹ := by ring
    have hinv : a⁻¹ = b⁻¹ := mul_left_cancel₀ hu hmul
    have hh := congrArg (fun t : ZMod l => t⁻¹) hinv
    simpa only [inv_inv] using hh
  exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- u≠0 の場合 C_u=-1．変数変換で 1 の項だけを除く． -/
theorem serreGaussC_nonzero (hl2 : l ≠ 2) (u : ZMod l) (hu : u ≠ 0) :
    serreGaussC l u = -1 := by
  classical
  have hbij := serreGaussC_bijective l u hu
  have hsum : (∑ t : ZMod l, serreLegendreSymbol l (1 - u * t⁻¹)) = 0 := by
    calc
      (∑ t : ZMod l, serreLegendreSymbol l (1 - u * t⁻¹)) =
          ∑ t : ZMod l, serreLegendreSymbol l t := by
        exact hbij.sum_comp (serreLegendreSymbol l)
      _ = 0 := serre_qr_symbol_sum_zero l hl2
  have hsplit : serreGaussC l u + serreLegendreSymbol l (1 - u * (0 : ZMod l)⁻¹) =
      ∑ t : ZMod l, serreLegendreSymbol l (1 - u * t⁻¹) := by
    exact Finset.sum_erase_add Finset.univ (fun t : ZMod l =>
      serreLegendreSymbol l (1 - u * t⁻¹)) (Finset.mem_univ 0)
  rw [inv_zero, mul_zero, sub_zero, serre_qr_symbol_one l, hsum] at hsplit
  omega

/-- Gauss 和を二乗し，添字を (t,z) から (t,u=t+z) に置換する． -/
theorem serreGaussSum_square_expand (hl2 : l ≠ 2) (w : L) (hw : w ^ l = 1) :
    serreGaussSum l w ^ 2 =
      ∑ u : ZMod l, (serreGaussCoefficient l u : L) * serreRootPower l w u := by
  classical
  unfold serreGaussSum
  rw [pow_two, Finset.sum_mul]
  calc
    (∑ t : ZMod l, ((serreLegendreSymbol l t : L) * serreRootPower l w t) *
        (∑ z : ZMod l, (serreLegendreSymbol l z : L) * serreRootPower l w z)) =
        ∑ t : ZMod l, ∑ z : ZMod l,
          (serreLegendreSymbol l (t * z) : L) * serreRootPower l w (t + z) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [serreLegendreSymbol_mul l hl2, Int.cast_mul, serreRootPower_add l w hw]
      ring
    _ = ∑ t : ZMod l, ∑ u : ZMod l,
        (serreLegendreSymbol l (t * (u - t)) : L) * serreRootPower l w u := by
      apply Finset.sum_congr rfl
      intro t ht
      -- u↦u-t は z↦t+z の逆写像である．
      let e : ZMod l ≃ ZMod l := {
        toFun := fun u => u - t
        invFun := fun z => z + t
        left_inv := by intro u; exact sub_add_cancel u t
        right_inv := by intro z; exact add_sub_cancel_right z t }
      calc
        (∑ z : ZMod l, (serreLegendreSymbol l (t * z) : L) * serreRootPower l w (t + z)) =
            ∑ u : ZMod l, (serreLegendreSymbol l (t * (u - t)) : L) * serreRootPower l w (t + (u - t)) := by
          exact (Equiv.sum_comp e (fun z : ZMod l =>
            (serreLegendreSymbol l (t * z) : L) * serreRootPower l w (t + z))).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u hu
          have heq : t + (u - t) = u := by ring
          rw [heq]
    _ = ∑ u : ZMod l, ∑ t : ZMod l,
        (serreLegendreSymbol l (t * (u - t)) : L) * serreRootPower l w u := by
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      unfold serreGaussCoefficient
      rw [Int.cast_sum, Finset.sum_mul]

/-- 補題1の中間計算：Σ C_u w^u = l． -/
theorem serreGaussC_weighted_sum (hl2 : l ≠ 2) (w : L) (hw : IsPrimitiveRoot w l) :
    (∑ u : ZMod l, (serreGaussC l u : L) * serreRootPower l w u) = (l : L) := by
  classical
  let s := (Finset.univ : Finset (ZMod l)).erase 0
  have hs : (∑ u ∈ s, serreRootPower l w u) = -1 := by
    have hsplit : (∑ u ∈ s, serreRootPower l w u) + serreRootPower l w 0 =
        ∑ u : ZMod l, serreRootPower l w u := by
      exact Finset.sum_erase_add Finset.univ (serreRootPower l w) (Finset.mem_univ 0)
    rw [serreRootPower_zero, serreRootPower_sum_zero l w hw] at hsplit
    calc
      (∑ u ∈ s, serreRootPower l w u) =
          (∑ u ∈ s, serreRootPower l w u) + 1 - 1 := by ring
      _ = -1 := by rw [hsplit, zero_sub]
  have hsplit : (∑ u ∈ s, (serreGaussC l u : L) * serreRootPower l w u) +
      (serreGaussC l 0 : L) * serreRootPower l w 0 =
      ∑ u : ZMod l, (serreGaussC l u : L) * serreRootPower l w u := by
    exact Finset.sum_erase_add Finset.univ (fun u : ZMod l =>
      (serreGaussC l u : L) * serreRootPower l w u) (Finset.mem_univ 0)
  calc
    (∑ u : ZMod l, (serreGaussC l u : L) * serreRootPower l w u) =
        (∑ u ∈ s, (serreGaussC l u : L) * serreRootPower l w u) +
          (serreGaussC l 0 : L) * serreRootPower l w 0 := hsplit.symm
    _ = (∑ u ∈ s, (-1 : L) * serreRootPower l w u) + ((l : L) - 1) * 1 := by
      rw [serreGaussC_zero l, serreRootPower_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      have hune : u ≠ 0 := (Finset.mem_erase.mp hu).1
      rw [serreGaussC_nonzero l hl2 u hune, Int.cast_neg, Int.cast_one]
    _ = (-1 : L) * (∑ u ∈ s, serreRootPower l w u) + ((l : L) - 1) * 1 := by
      rw [Finset.mul_sum]
    _ = (l : L) := by rw [hs]; ring

/-- （S010303 補題1）Gauss 和の平方は (-1)^ε(l) * l． -/
theorem serreGaussSum_sq (hl2 : l ≠ 2) (w : L) (hw : IsPrimitiveRoot w l) :
    serreGaussSum l w ^ 2 = (-1 : L) ^ serreEpsilon l * (l : L) := by
  calc
    serreGaussSum l w ^ 2 =
        ∑ u : ZMod l, (serreGaussCoefficient l u : L) * serreRootPower l w u := by
      exact serreGaussSum_square_expand l hl2 w hw.pow_eq_one
    _ = ∑ u : ZMod l, (serreLegendreSymbol l (-1) : L) *
        ((serreGaussC l u : L) * serreRootPower l w u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [serreGaussCoefficient_eq l hl2, Int.cast_mul, mul_assoc]
    _ = (serreLegendreSymbol l (-1) : L) *
        (∑ u : ZMod l, (serreGaussC l u : L) * serreRootPower l w u) := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [serreGaussC_weighted_sum l hl2 w hw, serre_qr_symbol_neg_one l hl2,
        Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Gauss 和は l が L で非零なら非零である（補題1より）． -/
theorem serreGaussSum_ne_zero (hl2 : l ≠ 2) (w : L) (hw : IsPrimitiveRoot w l)
    (hl : (l : L) ≠ 0) : serreGaussSum l w ≠ 0 := by
  intro hz
  have h := serreGaussSum_sq l hl2 w hw
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  have hsign : (-1 : L) ^ serreEpsilon l ≠ 0 := by
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact (mul_ne_zero hsign hl) h.symm

end GaussSum

section FrobeniusGaussSum

variable (l p : ℕ) [Fact l.Prime] [Fact p.Prime]
variable {L : Type*} [Field L] [CharP L p]

/-- Frobenius 写像は整数から来た元を固定する． -/
theorem serre_qr_intCast_pow (a : ℤ) : (a : L) ^ p = (a : L) := by
  calc
    (a : L) ^ p = myFrobenius L p (a : L) := by
      exact (myFrobenius_apply L p (a : L)).symm
    _ = (a : L) := by exact map_intCast (myFrobenius L p) a

/-- y^p=(p/l)y．Frobenius と z=px という添字変換を使う． -/
theorem serreGaussSum_frobenius (hl2 : l ≠ 2) (hlp : l ≠ p)
    (w : L) (hw : w ^ l = 1) :
    serreGaussSum l w ^ p = (serreLegendreInt l (p : ℤ) : L) * serreGaussSum l w := by
  classical
  let a : ZMod l := p
  have ha : a ≠ 0 := serre_qr_prime_cast_ne_zero l p hlp
  have hbij : Function.Bijective (fun x : ZMod l => a * x) := serre_qr_mul_bijective a ha
  have hcast : serreLegendreInt l (p : ℤ) = serreLegendreSymbol l a := by
    unfold serreLegendreInt
    rw [Int.cast_natCast]
  have hcoeff (x : ZMod l) : serreLegendreSymbol l x =
      serreLegendreSymbol l a * serreLegendreSymbol l (a * x) := by
    rw [serreLegendreSymbol_mul l hl2, ← mul_assoc, ← pow_two,
      serre_qr_symbol_sq l a ha, one_mul]
  unfold serreGaussSum
  calc
    (∑ x : ZMod l, (serreLegendreSymbol l x : L) * serreRootPower l w x) ^ p =
        myFrobenius L p (∑ x : ZMod l, (serreLegendreSymbol l x : L) * serreRootPower l w x) := by
      exact (myFrobenius_apply L p _).symm
    _ = ∑ x : ZMod l, myFrobenius L p
        ((serreLegendreSymbol l x : L) * serreRootPower l w x) := by rw [map_sum]
    _ = ∑ x : ZMod l, (serreLegendreSymbol l x : L) * serreRootPower l w (a * x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [myFrobenius_apply, mul_pow, serre_qr_intCast_pow p,
        ← serreRootPower_mul_nat l w hw x p]
    _ = ∑ x : ZMod l, (serreLegendreSymbol l a : L) *
        ((serreLegendreSymbol l (a * x) : L) * serreRootPower l w (a * x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hh := congrArg (fun z : ℤ => (z : L)) (hcoeff x)
      rw [Int.cast_mul] at hh
      rw [← mul_assoc]
      exact congrArg (fun z : L => z * serreRootPower l w (a * x)) hh
    _ = (serreLegendreSymbol l a : L) *
        (∑ x : ZMod l, (serreLegendreSymbol l (a * x) : L) * serreRootPower l w (a * x)) := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [hcast]
      have hsum := hbij.sum_comp (fun z : ZMod l =>
        (serreLegendreSymbol l z : L) * serreRootPower l w z)
      rw [hsum]

/-- （S010303 補題2）y^(p-1)=(p/l)．y≠0 なので約分できる． -/
theorem serreGaussSum_pow_pred (hl2 : l ≠ 2) (hlp : l ≠ p)
    (w : L) (hw : IsPrimitiveRoot w l) :
    serreGaussSum l w ^ (p - 1) = (serreLegendreInt l (p : ℤ) : L) := by
  have hlne : (l : L) ≠ 0 := by
    intro hz
    have hd : p ∣ l := (CharP.cast_eq_zero_iff L p l).mp hz
    exact serre_qr_prime_not_dvd p l hlp.symm hd
  have hyne : serreGaussSum l w ≠ 0 := serreGaussSum_ne_zero l hl2 w hw hlne
  have hp : Nat.Prime p := Fact.out
  have hpred : p - 1 + 1 = p := by have := hp.two_le; omega
  apply mul_right_cancel₀ hyne
  rw [← pow_succ, hpred]
  exact serreGaussSum_frobenius l p hl2 hlp w hw.pow_eq_one

end FrobeniusGaussSum

section Reciprocity

variable (l p : ℕ) [Fact l.Prime] [Fact p.Prime]

/-- 素数 l が体の中で非零なら，代数閉体に原始 l 乗根が存在する．
X^l-1 は分離多項式で，l 個の相異なる根を持つ．
1 以外の根の位数は l の正の約数なので l である． -/
theorem serre_qr_exists_primitive_root {L : Type*} [Field L] [IsAlgClosed L]
    (hl : (l : L) ≠ 0) : ∃ w : L, IsPrimitiveRoot w l := by
  classical
  have hlp : Nat.Prime l := Fact.out
  let P : Polynomial L := Polynomial.X ^ l - 1
  -- l が標数で割り切れないので P は分離多項式．
  have hsep : P.Separable := by
    exact Polynomial.X_pow_sub_one_separable_iff.mpr hl
  have hPne : P ≠ 0 := hsep.ne_zero
  -- P の次数は l．
  have hdegree : P.natDegree = l := by
    change (Polynomial.X ^ l - 1 : Polynomial L).natDegree = l
    calc
      (Polynomial.X ^ l - 1 : Polynomial L).natDegree =
          (Polynomial.X ^ l : Polynomial L).natDegree := by
        apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        exact hlp.pos
      _ = l := Polynomial.natDegree_X_pow l
  -- 代数閉体では根の個数（重複込み）は次数に等しい．
  -- 分離性から重複がないため Finset に移しても個数は変わらない．
  have hcard : P.roots.toFinset.card = l := by
    calc
      P.roots.toFinset.card = P.roots.card := by
        exact Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)
      _ = P.natDegree := by
        exact IsAlgClosed.card_roots_eq_natDegree
      _ = l := hdegree
  -- 原始根が存在しないと仮定すると，すべての根が 1 になってしまう．
  by_contra hnone
  have hsub : P.roots.toFinset ⊆ ({1} : Finset L) := by
    intro w hw
    have hmem : w ∈ P.roots := Multiset.mem_toFinset.mp hw
    have hroot : P.IsRoot w := (Polynomial.mem_roots hPne).mp hmem
    have hpow : w ^ l = 1 := by
      change Polynomial.eval w (Polynomial.X ^ l - 1 : Polynomial L) = 0 at hroot
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hroot
      exact sub_eq_zero.mp hroot
    apply Finset.mem_singleton.mpr
    by_contra hwne
    -- w^l=1 より ord(w) | l．l は素数なので ord(w)=1 または l．
    have hd : orderOf w ∣ l := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hord : orderOf w = l := by
      rcases (Nat.dvd_prime hlp).mp hd with h1 | h2
      · have hh : w ^ orderOf w = 1 := pow_orderOf_eq_one w
        rw [h1, pow_one] at hh
        exact (hwne hh).elim
      · exact h2
    -- ord(w)=l なので w は原始 l 乗根．
    have hprim : IsPrimitiveRoot w l := by
      constructor
      · exact hpow
      · intro m hm
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr hm
    exact hnone ⟨w, hprim⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_singleton] at hle
  exact (not_le_of_gt hlp.one_lt) hle

/-- χ((-1)^ε(l))=(-1)^(ε(l)ε(p))（定理5の応用）． -/
theorem serre_qr_sign_factor (hp2 : p ≠ 2) :
    serreLegendreInt p ((-1 : ℤ) ^ serreEpsilon l) =
      (-1 : ℤ) ^ (serreEpsilon l * serreEpsilon p) := by
  have he : serreEpsilon l = 0 ∨ serreEpsilon l = 1 := by
    unfold serreEpsilon
    omega
  rcases he with he | he
  · simp only [he, pow_zero, zero_mul]
    exact serreLegendre_one p
  · simp only [he, pow_one, one_mul]
    exact serreLegendre_neg_one p hp2

/-- 符号付き l の Legendre 記号を補題1・2から計算する． -/
theorem serre_qr_signed_prime (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p) :
    serreLegendreInt p ((-1 : ℤ) ^ serreEpsilon l * (l : ℤ)) =
      serreLegendreInt l (p : ℤ) := by
  letI : CharP (AlgebraicClosure (ZMod p)) p := AlgebraicClosure.instCharP (ZMod p)
  let φ : ZMod p →+* AlgebraicClosure (ZMod p) := algebraMap (ZMod p) _
  have hlne : (l : AlgebraicClosure (ZMod p)) ≠ 0 := by
    intro hz
    have hd : p ∣ l := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p l).mp hz
    exact serre_qr_prime_not_dvd p l hlp.symm hd
  obtain ⟨w, hw⟩ := serre_qr_exists_primitive_root l hlne
  let y := serreGaussSum l w
  let a : ℤ := (-1 : ℤ) ^ serreEpsilon l * (l : ℤ)
  have hy : y ^ 2 = φ (a : ZMod p) := by
    calc
      y ^ 2 = (-1 : AlgebraicClosure (ZMod p)) ^ serreEpsilon l *
          (l : AlgebraicClosure (ZMod p)) := serreGaussSum_sq l hl2 w hw
      _ = (a : AlgebraicClosure (ZMod p)) := by
        dsimp [a]
        rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      _ = φ (a : ZMod p) := (map_intCast φ a).symm
  have hroot : (serreLegendreInt p a : AlgebraicClosure (ZMod p)) = y ^ (p - 1) := by
    exact serreLegendreSymbol_eq_root_power p hp2 φ (a : ZMod p) y hy
  have hfrob : y ^ (p - 1) = (serreLegendreInt l (p : ℤ) : AlgebraicClosure (ZMod p)) := by
    exact serreGaussSum_pow_pred l p hl2 hlp w hw
  have hcast : (serreLegendreInt p a : ZMod p) = (serreLegendreInt l (p : ℤ) : ZMod p) := by
    apply fieldRingHom_injective φ
    simp only [map_intCast]
    exact hroot.trans hfrob
  apply serre_signed_cast_injective p hp2
  · exact serreLegendreSymbol_values p (a : ZMod p)
  · exact serreLegendreSymbol_values l ((p : ℤ) : ZMod l)
  · exact hcast

/-- （S010303 定理6）Gauss の平方剰余の相互法則． -/
theorem serre_quadratic_reciprocity (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p) :
    serreLegendreInt p (l : ℤ) =
      serreLegendreInt l (p : ℤ) * (-1 : ℤ) ^ (serreEpsilon l * serreEpsilon p) := by
  let s : ℤ := (-1) ^ (serreEpsilon l * serreEpsilon p)
  have hs : s * s = 1 := by
    change (-1 : ℤ) ^ (serreEpsilon l * serreEpsilon p) *
      (-1 : ℤ) ^ (serreEpsilon l * serreEpsilon p) = 1
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h := serre_qr_signed_prime l p hl2 hp2 hlp
  rw [serreLegendreInt_mul p hp2, serre_qr_sign_factor l p hp2] at h
  change s * serreLegendreInt p (l : ℤ) = serreLegendreInt l (p : ℤ) at h
  calc
    serreLegendreInt p (l : ℤ) = 1 * serreLegendreInt p (l : ℤ) := by rw [one_mul]
    _ = (s * s) * serreLegendreInt p (l : ℤ) := by rw [hs]
    _ = s * (s * serreLegendreInt p (l : ℤ)) := by rw [mul_assoc]
    _ = s * serreLegendreInt l (p : ℤ) := by rw [h]
    _ = _ := by exact mul_comm _ _

/-- 注意1前半：少なくとも一方が 1 mod 4 なら記号は一致する． -/
theorem serre_reciprocity_same (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p)
    (h : l % 4 = 1 ∨ p % 4 = 1) :
    serreLegendreInt p (l : ℤ) = serreLegendreInt l (p : ℤ) := by
  have hl : Nat.Prime l := Fact.out
  have hp : Nat.Prime p := Fact.out
  have he : serreEpsilon l * serreEpsilon p = 0 := by
    rcases h with h | h
    · rw [serreEpsilon_eq_if l (hl.odd_of_ne_two hl2), if_pos h, zero_mul]
    · rw [serreEpsilon_eq_if p (hp.odd_of_ne_two hp2), if_pos h, mul_zero]
  rw [serre_quadratic_reciprocity l p hl2 hp2 hlp, he, pow_zero, mul_one]

/-- 注意1後半：双方が 3 mod 4 なら記号は反対になる． -/
theorem serre_reciprocity_opposite (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p)
    (hl3 : l % 4 = 3) (hp3 : p % 4 = 3) :
    serreLegendreInt p (l : ℤ) = -serreLegendreInt l (p : ℤ) := by
  have hl : Nat.Prime l := Fact.out
  have hp : Nat.Prime p := Fact.out
  have hel : serreEpsilon l = 1 := by
    rw [serreEpsilon_eq_if l (hl.odd_of_ne_two hl2), if_neg (by omega)]
  have hep : serreEpsilon p = 1 := by
    rw [serreEpsilon_eq_if p (hp.odd_of_ne_two hp2), if_neg (by omega)]
  rw [serre_quadratic_reciprocity l p hl2 hp2 hlp, hel, hep, one_mul, pow_one, mul_neg_one]

/-- 注意1：少なくとも一方が 1 mod 4 の場合の平方剰余判定． -/
theorem serre_reciprocity_square_iff (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p)
    (h : l % 4 = 1 ∨ p % 4 = 1) :
    (∃ x : ZMod p, x ^ 2 = (l : ZMod p)) ↔
      (∃ y : ZMod l, y ^ 2 = (p : ZMod l)) := by
  have hlne := serre_qr_prime_cast_ne_zero p l hlp.symm
  have hpne := serre_qr_prime_cast_ne_zero l p hlp
  rw [← serreLegendreSymbol_eq_one_iff_square p hp2 _ hlne,
    ← serreLegendreSymbol_eq_one_iff_square l hl2 _ hpne]
  have he := serre_reciprocity_same l p hl2 hp2 hlp h
  simp only [serreLegendreInt, Int.cast_natCast] at he
  rw [he]

/-- 注意1：双方が 3 mod 4 の場合，片方だけが平方剰余である． -/
theorem serre_reciprocity_square_iff_not (hl2 : l ≠ 2) (hp2 : p ≠ 2) (hlp : l ≠ p)
    (hl3 : l % 4 = 3) (hp3 : p % 4 = 3) :
    (∃ x : ZMod p, x ^ 2 = (l : ZMod p)) ↔
      ¬ (∃ y : ZMod l, y ^ 2 = (p : ZMod l)) := by
  have hlne := serre_qr_prime_cast_ne_zero p l hlp.symm
  have hpne := serre_qr_prime_cast_ne_zero l p hlp
  rw [← serreLegendreSymbol_eq_one_iff_square p hp2 _ hlne,
    ← serreLegendreSymbol_eq_one_iff_square l hl2 _ hpne]
  have he := serre_reciprocity_opposite l p hl2 hp2 hlp hl3 hp3
  simp only [serreLegendreInt, Int.cast_natCast] at he
  rcases serre_qr_symbol_sign l (p : ZMod l) hpne with hs | hs
  · rw [he, hs]
    norm_num
  · rw [he, hs]
    norm_num

end Reciprocity

/-! ## 注意2：教科書の計算例 (29/43)=-1 -/

/-- 整数の素体への像が等しければ Legendre 記号も等しい． -/
theorem serreLegendreInt_eq_of_cast_eq (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (h : (a : ZMod p) = (b : ZMod p)) : serreLegendreInt p a = serreLegendreInt p b := by
  unfold serreLegendreInt
  rw [h]

section NumericalExample

local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- 教科書の計算例．相互法則，乗法性，定理5を順に使用する． -/
theorem serre_reciprocity_example_29_43 : serreLegendreInt 43 29 = -1 := by
  have htwo : serreLegendreInt 29 2 = -1 := by
    calc
      serreLegendreInt 29 2 = (-1 : ℤ) ^ serreOmega 29 := by
        exact serreLegendre_two 29 (by decide)
      _ = -1 := by decide
  calc
    serreLegendreInt 43 29 = serreLegendreInt 29 43 := by
      exact serre_reciprocity_same 29 43 (by decide) (by decide) (by decide) (Or.inl (by decide))
    _ = serreLegendreInt 29 14 := by
      apply serreLegendreInt_eq_of_cast_eq
      decide
    _ = serreLegendreInt 29 (2 * 7) := by rfl
    _ = serreLegendreInt 29 2 * serreLegendreInt 29 7 := by
      exact serreLegendreInt_mul 29 (by decide) 2 7
    _ = -serreLegendreInt 29 7 := by rw [htwo, neg_one_mul]
    _ = -serreLegendreInt 7 29 := by
      -- まず符号を付ける前の等式を証明する．
      have h : serreLegendreInt 29 7 = serreLegendreInt 7 29 := by
        exact serre_reciprocity_same 7 29 (by decide) (by decide)
          (by decide) (Or.inr (by decide))
      -- 等式の両辺に負号を付ける．
      exact congrArg (fun a : ℤ => -a) h
    _ = -serreLegendreInt 7 1 := by
      have h : serreLegendreInt 7 29 = serreLegendreInt 7 1 := by
        apply serreLegendreInt_eq_of_cast_eq
        decide
      rw [h]
    _ = -1 := by rw [serreLegendre_one 7]

end NumericalExample

end SerreNumberTheory
