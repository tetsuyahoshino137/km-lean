# 実際の有限ベクトル期待値

`KM/FiniteExpectation.lean`、namespace `KM.DiscreteProb`。
原稿 `260908main5.tex` の 1673–1682 行で用いる期待値の線形性と
条件付き期待値のノルム収縮に対応する一般的な有限和の補助結果。

`p : DiscreteProb Ω`、有限 `Ω`、実ノルム空間 `E` に対して

\[
\operatorname{mean}_p(f)=\sum_{\omega\in\Omega}p(\omega)f(\omega)
\]

を実際に定義した。`p` の既存フィールドである非負性と総和 1 を使って、
定数の期待値、和・差・スカラー倍・有限和との交換、連続線形写像との交換、
単調性、非負性、`‖mean f‖ ≤ mean ‖f‖`、一様ノルム上界を証明した。
有限和なので `E` の完備性を要求しない。`mean_eq_tsum` は、同じ有限型の
列挙インスタンスを変えても期待値が変わらないことを既存の `tsum_fintype`
を使って接続する。

正の確率を持つ事象 `S` については

\[
p(\omega\mid S)=\frac{1_S(\omega)p(\omega)}{p(S)}
\]

という新しい `DiscreteProb` を `condition` で構成し、非負性、総和 1、
事象外での質量 0 を実証した。`condition_mean` と `condition_mean_real`
はベクトル・実数の条件付き期待値を元の有限和へ戻す。
`condition_mean_congr` は条件付け事象上でのみ一致する関数の期待値を等しくする。
条件付けの分母が正という入力は必要であり、零事象上の条件付き期待値は
ここでは定義していない。実ノイズの prefix ではこの正性を既証明結果から供給する。

数学的な代替証明や追加の数学仮定はない。任意の無限確率空間の条件付き期待値、
PDE 解の存在、Taylor 正則性、あるいは一段整合性全体を本ファイルで証明した
という意味ではない。

検証: `logs/finite-expectation-build.log` および
`scripts/finite_expectation_audit.lean`、`logs/finite-expectation-axioms.log`。
全 19 定理の再帰的公理依存は標準の
`propext`、`Classical.choice`、`Quot.sound` のみ。監査 exit 0。
