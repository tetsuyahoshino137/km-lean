# 公開PDE形式化の調査記録

解析の周辺結果を探すため、公開一次資料
[weiran-sun/pde](https://github.com/weiran-sun/pde)を参照用に取得した。
固定snapshotは`0ab5d79a0d7ad10deeb48b033c0025311214dc5c`、ライセンスApache-2.0、
参照先のtoolchainはLean4.30.0。本プロジェクトのLean4.24.0は変更していない。

取得場所は`vendor/pde-reference`。外部のbuildスクリプトは実行していない。
熱核・熱方程式の一変数証明のソースと宣言を読み、証明穴を検索したが、
**この外部プロジェクトを本環境でビルド・公理監査したとは報告しない**。
外部リポジトリの完成の自己申告を数学的正しさの証拠には使わない。

現時点でこの参照先のファイルは本プロジェクトへimportしておらず、
KMの公理依存・ビルド結果に寄与していない。本プロジェクトのHeatKernel、
HeatC1、GaussianMoments、HeatContinuity、HeatSemigroupは固定Mathlibから証明している。
本原稿の多次元・非線形・BUC空間の議論にはさらに独自の証明が必要である。

正しさの唯一の対象原稿は引き続き指定TeXであり、この調査は原稿の置換ではない。
