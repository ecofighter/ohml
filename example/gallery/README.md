# OHML 量子プログラム例集

段階計算の標準的な書き方で書いた量子プログラムの例。生成器を
`Code q Qubits -> Code q Qubits` のコード変換として書き、escape の中で生成器を呼び、
開いたコード `quote q { fn r -> unquote q (f (quote q { r })) }` で回路全体を包む。
量子 stage には分岐・再帰・算術を書かず、ゲートの添字は変数か定数にしている。

実行は `ohml run --engine=eval|vm <file>`。`results.txt` は `e7e89eb` の時点での
両エンジンの結果と backend に届いたゲート列 (`--backend=openqasm:aer -v` の
OpenQASM ログから採った)。

ゲート集合は `H X Y Z CNOT SWAP Toffoli` だけなので、位相・回転ゲートを使う部分
(QFT の制御回転、変分回路の連続パラメータ) は骨格やビット列での代用になっている。

| ファイル | 内容 | 結果 (eval = vm) | backend に届く回路 |
|---|---|---|---|
| `00_existing/listing1` | 奇数番目に X (`example/quantum_loop.ohml` と同じ) | `[T;F;T;F;T;F;T;F;T;F]` | 10 qubit, 5 gate |
| `00_existing/listing2` | 元の Listing 2 (`example/rejected/search_region_prelude.ohml`。region の前置部で外の関数を呼ぶので拒否される) の古典の前置部を region の外へ出した形。`example/search.ohml` と同じ内容 | `3` | 3 回路: 7q/14g, 3q/6g, 2q/1g |
| `00_existing/listing2_generated_oracle` | 同じ探索で、oracle を 1 つの再帰で任意長に生成 | `7` | 3 回路: 9q/18g, 3q/6g, 2q/1g |
| `01_ghz/ghz` | GHZ 状態の準備 (n=5) | 全 `false` か全 `true` | 5q/5g |
| `02_qft/qft` | QFT のループ構造の骨格 (n=5、2 回適用) | 入力と同じ `[T;F;F;T;T]` | 5q/14g |
| `03_grover/grover` | Grover 探索。oracle・拡散・多重制御 Z をコード変換として合成し、反復回数を古典で決める | `[T;F;T]` (確率約 0.945) | 3q/43g |
| `03_grover/grover_modular` | 同じ回路を、閉じた回路の部品を `@[q]` で継いで作る版 | `[T;F;T]` (同上) | 3q/43g |
| `04_bv_dj/bv` | Bernstein-Vazirani。古典の秘密列から oracle を生成 | 秘密列 `[T;F;T;T;F]` | 6q/14g |
| `04_bv_dj/dj` | Deutsch-Jozsa。oracle は黒箱として渡す | `(true, true, false, false)` | 4 回路: 5q/9,10,12,11g |
| `05_adder/adder` | ripple-carry 加算器 (4 bit、11+6) | `17` | 10q/25g |
| `06_repetition/repetition` | 反復符号 (d=5) の符号化と syndrome 測定、古典の後処理 | `((3,[T×5]),(0,[F×5]),(-1,[T×5]),(4,…))` | 4 回路: 9q/13,13,12,14g |
| `06_repetition/repetition_decoder_code` | 復号器を閉じた古典コードにして測定後に開く版 | `([T×5],[F×5],[T×5])` | 3 回路: 9q/13,13,12g |
| `07_rus/rus` | 成功するまで繰り返す手続き | `(試行回数, [T;T])` | 試行ごとに 3q/3g |
| `08_variational/variational` | 変分法の形の古典ループ (パラメータはビット列) | `([T;F;T;T;T;F], 0, 5)` | 5 回路: 6q/5..9g |
| `09_distributed/distributed` | 量子区間を古典の制御でつなぐ加算の連鎖 | `(7, 5, true)` | 5 回路: 10q/25g |
| `09_distributed/distributed_adaptive` | 1 つの region に量子区間が 2 つあり、2 つ目の回路を 1 つ目の測定結果から生成 | `(秘密列, 秘密列)` | 6q/14g と 5q/3g |
| `10_library/polymorphic_generator_library` | 生成器を classifier 多相にして `@[q]` で共有する形 | `[T;F;T]` | 3q/2g |
