# Finite-noise comparison: 数値再帰部分の証明

唯一の数学的基準は、読み取り専用の `paper/260908main5.tex`。対象は原稿 1681–1724 行の、後向き・前向き誤差再帰の有限回反復である。原稿を変更していない。

## 証明範囲

`KM/FiniteNoiseBounds.lean` は、数値列が原稿の scalar recurrence を満たすことを明示的に仮定し、その有限 Gronwall 評価と指数上界を証明する。確率空間、条件付き期待値、PDE 解、one-step consistency からその recurrence を導く部分は未接続であり、このファイルの成功を finite-noise comparison lemma 全体の完全検証とは数えない。

数値定理には Markov 性も equilibrium 一意性も現れない。`forward_noise_bound_all_histories` は、任意の型 Ω で添字付けた数値列全てに、同じ定数による state/control error 上界を与える。Ω の要素を全履歴または経路と解釈でき、Ω に有限性、確率法則、独立性等の構造を課していない。ただし scalar recurrence は各履歴で成立するという入力が必要である。

## 原稿対応

| 原稿行 | Lean 定理 | 証明した数値内容 |
|---|---|---|
| 1697–1700 | `inverse_one_sub_le` | 0≤z≤1/2 なら (1−z)⁻¹≤1+2z。z=hC₀ として適用 |
| 1700–1704 | `finite_gronwall_backward`, `finite_gronwall_backward_uniform` | a_N≤0、a_k≤q(a_(k+1)+b)、q≥1、b≥0 から a_k≤(N−k)q^(N−k)b≤Nq^N b |
| 1703–1704 | `euler_factor_pow_le_exp`, `backward_factor_pow_le_exp` | Nh=1 から (1+hC)^N≤exp C、および (1+2hC₀)^N≤exp(2C₀) |
| 1706 | `accumulated_local_error` | 実指数 `Real.rpow` で N(hLρ+Ch^(1+γ))=Lρ+Ch^γ。原稿には γ=β/2 として適用 |
| 1697–1706 | `backward_noise_bound` | (1−hC₀)a_k≤a_(k+1)+hLρ+Ch^(1+γ)、a_N=0、0≤a_k から a_k≤exp(2C₀)(Lρ+Ch^γ) |
| 1706 | `backward_noise_bound_zero_lipschitz` | C₀=0 における a_k≤Lρ+Ch^γ を同じ証明から明示的に導出 |
| 1721–1724 | `finite_gronwall_forward`, `forward_noise_bound` | a_(k+1)≤(1+hC₀)a_k+hδ、a_0=0 から a_k≤exp(C₀)δ。δ=C(ρ+h^(β/2)) と置ける |
| 1724 | `control_error_from_state_error` | control≤δ+C₀ state から control≤(1+C₀ exp(C₀))δ |
| 1724 | `forward_noise_bound_all_histories` | 上記 state/control bound が、同じ入力を満たす全履歴で同時に成立 |

## 数学的仮定を隠さないための境界

後向きの `a_k` は実数の非負誤差列である。原稿での適用は `a_k=‖𝒟_k‖∞` だが、**条件付き期待値の L∞ contraction、tower property、PDE 恒等式、Taylor/Hölder の一段誤差をこのファイルで証明したことにはしていない**。それらが 1697–1698 行の recurrence を与えることが未検証入力である。

前向きの `a_k` は実数誤差列であり、原稿での適用は各経路の `|X_k−X̂_k|`。共通 noise の pathwise cancellation と drift の Lipschitz 性から 1721–1722 行の recurrence が得られることは、現在は入力として残している。原稿の確率/PDE objects にこの入力を実装する義務は、この数値定理の成功によって消えない。

γ の範囲は数値部分では任意の実数に一般化した。h>0 であれば指数加法則を使えるからである。これは PDE/Hölder estimates が任意の γ に成立するとの主張ではなく、原稿の利用箇所では依然 γ=β/2 である。

## 誤り・省略・別証明・実装障害

- **数学的誤り:** 明示した非負性、hC₀≤1/2、Nh=1 と recurrence の下で、担当した数値反復に矛盾は検出していない。
- **未検証の省略:** recurrence を確率/PDE から導く部分、global Hölder bounds、一段 consistency、noise cancellation の実確率モデルへの接続は別義務として残る。
- **別証明:** 原稿の中間の幾何級数表示は使わず、直接の帰納法で k q^k b を証明し、後向きは列の反転で導出した。最終上界は原稿と同じであり、q−1 や C₀ で割らないため C₀=0 も同じ証明に含まれる。
- **実装障害:** 数値非負性 tactic が `1≤1+x` を直接扱わない箇所で、積の非負性と線形計算に置き換えた。数学的な追加仮定や証明穴は導入していない。

## 再実行

```text
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.FiniteNoiseBounds
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/finite_noise_audit.lean
```

build と監査の実出力は `logs/finite_noise_build.log`、`logs/finite_noise_axioms.log` に記録する。公理監査は、本ファイルの主要 9 定理にユーザー定義公理や未完了証明由来の依存がないことを確認するためのもの。Lean/Mathlib の標準基礎依存は別に明示する。

2026-09-09 実行結果: build、監査とも exit 0。主要 9 定理は全て `[propext, Classical.choice, Quot.sound]` の標準基礎依存のみだった。`sorry`、`admit`、独自 `axiom` 宣言はない。
