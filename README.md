# lean-quantum-circuit

有限次元複素ユニタリー行列の two-level 分解と、量子回路への厳密合成を
Lean で形式化するプロジェクトです。

## 固定バージョン

- Lean: `leanprover/lean4:v4.31.0`
- mathlib: `v4.31.0`
- mathlib commit: `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`

`lean-toolchain`、`lakefile.lean`、`lake-manifest.json` に固定されています。

## 数学的規約

- 状態は列ベクトルで、行列は左から作用します。
- 回路リストは左から右へ時間が進みます。
- `[g₁, …, gₘ]` の denotation は `Gₘ ⋯ G₁` です。
- computational bit は `false ↔ 0`、`true ↔ 1` です。
- `Rz` と `Ry` は次の convention です。

  ```text
  Rz θ = diag(exp(-iθ/2), exp(iθ/2))
  Ry θ = [[cos(θ/2), -sin(θ/2)],
          [sin(θ/2),  cos(θ/2)]]
  ```

- `basisFinEquiv` は `Fintype.equivFin` の列挙を使うため、endian 順序を公開仕様に
  していません。wire `q` の bit は常に `x q` です。

## 主な実装

- `UMat`, `U2`, `Basis`, chronological product、reindex
- global-phase equivalence `PhaseEq` と `globalPhase`
- two-level unitary の構造・埋め込み・逆・時間順 denotation
- 角度を使わない複素 Givens rotation
- first-column elimination と次元帰納による一般 `d ≥ 2` の two-level factorization
- qubit basis への factorization reindex
- `U2 + CNOT`、rotation、global-phase、MCU の型付き回路言語と意味論
- Gray path、two-level→MCU conjugation、negative-control normalization
- continuous functional calculus による unitary square root
- 一量子ビット unitary の厳密な Euler ZYZ 分解
- singly controlled `U(2)` の exact `U2 + CNOT` 分解
- `U2` 回路から rotation-only / rotation-plus-phase 回路への compiler
- exact/projective verifier と kernel-checkable certificate 型

公開 import は `QuantumCircuit.lean` です。

## 主な公開 API

| 領域 | definition | correctness theorem |
| --- | --- | --- |
| 一般次元の two-level 分解 | `factorTwoLevel` | `factorTwoLevel_correct` |
| qubit basis 上の two-level 分解 | `factorQubitTwoLevel` | `factorQubitTwoLevel_correct` |
| two-level から MCU | `compileTwoLevelListToMCU` | `compileTwoLevelListToMCU_correct` |
| positive / mixed-control MCU の除去 | `compilePositiveMCU`, `compileMCU`, `compileMCUCircuit` | 各 definition と同名の `_correct` theorem |
| 一量子ビット Euler data | `eulerZYZ` | `exists_euler_zyz`, `eulerZYZ_correct` |
| rotation compiler | `compileU2CircuitToRotation`, `compileU2CircuitToRotationExact` | `compileU2CircuitToRotation_correct_upToPhase`, `compileU2CircuitToRotationExact_correct` |
| トップレベル合成 | `synthesizeU2CNOT`, `synthesizeRotation`, `synthesizeRotationExact` | `synthesizeU2CNOT_correct`, `synthesizeRotation_correct_upToPhase`, `synthesizeRotationExact_correct` |

`synthesizeU2CNOT` は

```text
factorQubitTwoLevel
→ compileTwoLevelListToMCU
→ compileMCUCircuit
```

を合成します。出力の `U2Circuit n` は元の `n` wires 上の一量子ビット
`U(2)` gate と CNOT だけを含みます。`synthesizeRotation` の出力は `Rz`,
`Ry`, CNOT のみで入力と `PhaseEq`、`synthesizeRotationExact` の出力はそれらに
`GlobalPhase` を加えた言語で入力と厳密に等しくなります。

## 実装方式

### First-column Givens factorization

`Factorization.lean` では、角度を使わない複素 Givens block を `(0, q)` に埋め込み、
左から順に掛けて第一列の非先頭成分を消去します。先頭成分が非負実数であることと
unitarity から、消去後の第一列・第一行がともに標準基底 `e₀` になることを証明し、
残る tail block を一つ小さい unitary として取り出します。tail の再帰分解を持ち上げ、
消去回路を逆順・各 gate の逆にして連結する次元帰納により、任意の `d ≥ 2` で
`denoteTwoLevelList (factorTwoLevel hd U) = U` を得ます。qubit 版は
`basisFinEquiv` で `Fin (2 ^ n)` へ reindex してから同じ定理を戻します。

### Ancilla-free multi-control elimination

negative control は最初に X conjugation で positive-control circuit へ正規化します。
positive control が 0 本なら一量子ビット gate、1 本なら証明済みの singly controlled
`U(2)` 分解を使います。2 本以上では controls を `b :: R` と分け、
`V := unitarySqrt U` (`V * V = U`) に対して次の5段を時間順に再帰生成します。

```text
b-controlled V on target
R-controlled X on b
b-controlled V⁻¹ on target
R-controlled X on b
R-controlled V on target
```

`unitarySqrt` は有限 spectrum 上で選んだ複素平方根を continuous functional calculus
に通し、得られる根が unitary で厳密に二乗して `U` になることを証明します。再帰は
control list の長さで減少し、すべての出力は同じ `U2Circuit n` なので追加 ancilla は
導入されません。正当性は `compilePositiveMCU_correct`, `compileMCU_correct`,
`compileMCUCircuit_correct` で厳密な denotation equality として与えます。

### Euler ZYZ

`EulerZYZ.lean` では `det U` の unit-circle square root `z` を取り、
`S = z⁻¹ • U` として `det S = 1` に正規化します。`adjugate S = star S` から
`SU(2)` の成分形を導き、`a = S₀₀`, `b = S₀₁`,
`p = arg a`, `q = arg (-b)` に対して

```text
β = 2 arccos ‖a‖,  α = -(p + q),  γ = q - p
```

と置き、polar reconstruction と行列成分の計算で
`U = z • (Rz α * Ry β * Rz γ)` を証明します。使用する polar lemma は零成分でも
成立するため、零の場合分けは不要です。時間順の rotation list は
`[Rz γ, Ry β, Rz α]` です。projective compiler は `z` を落とし、exact compiler は
`GlobalPhase z` を先頭に出力します。

## 主なファイル

| ファイル | 責務 |
| --- | --- |
| `QuantumCircuit/Basic.lean`, `QuantumCircuit/PhaseEq.lean` | unitary matrix、時間順積、global phase equality |
| `QuantumCircuit/Matrix/Givens.lean`, `Factorization.lean` | 複素 Givens と一般次元の two-level 分解 |
| `QuantumCircuit/Matrix/ReindexBasis.lean`, `QubitFactorization.lean` | computational basis への reindex |
| `QuantumCircuit/Circuit/Syntax.lean`, `Semantics.lean`, `Basis.lean` | primitive circuit 型と denotation |
| `QuantumCircuit/Circuit/GrayPath.lean`, `CompileTwoLevel.lean` | Gray path による two-level から MCU への変換 |
| `QuantumCircuit/Circuit/NegativeControls.lean`, `ControlledU.lean`, `UnitarySqrt.lean`, `CompileMCU.lean` | negative control、controlled-U、ancilla-free MCU 除去 |
| `QuantumCircuit/Circuit/Rotations.lean`, `EulerZYZ.lean`, `CompileRotation.lean` | rotation convention、Euler 証明、rotation compiler |
| `QuantumCircuit/Circuit/Universality.lean` | 3種類のトップレベル合成と正当性定理 |
| `QuantumCircuit/Verification.lean`, `Tests.lean` | verifier、certificate、theorem-level regression tests |

## verifier の注意

任意の `ℝ` / `ℂ` 成分に対する等式判定は一般には実行可能ではありません。
そのため `verifyU2Exact`、`verifyRotationExact`、
`verifyRotationUpToPhase`、`verifyRotationWithPhaseWitness` は classical decidability
を使う `noncomputable` 関数です。明示的な phase witness を渡しても任意の複素行列の
等式判定は非計算的なままです。各 verifier には次の形の完全仕様定理があります。

```text
verify ... = true ↔ specification
```

仕様 predicate は `ExactEquivalentU2`, `ExactEquivalentRotationPhase`,
`ProjectivelyEquivalentRotation` です。proof bundle として
`U2DecompositionCertificate`, `RotationDecompositionCertificate`,
`RotationExactDecompositionCertificate` があり、対応する合成 wrapper は
`synthesizeU2CNOTCertificate`, `synthesizeRotationCertificate`,
`synthesizeRotationExactCertificate` です。実際の保証は proposition と Lean kernel が
検査する certificate の proof field です。

これらを任意複素数入力に対する実行可能な数値 checker として扱ってはいけません。
また `unitarySqrt` は有限 spectrum 上の根を選び、公開 `eulerZYZ` は存在定理から
Euler data を、projective certificate は `PhaseEq` から phase witness をそれぞれ
`Classical.choose` で選びます。このため、それらに依存する compiler・合成関数・
certificate constructor も `noncomputable` です。これは論理的な存在と正当性を弱める
ものではありませんが、数値 synthesis engine を提供するという意味ではありません。

## 現在の範囲

gate count 最適化、hardware topology、Clifford+T など有限 gate set への近似、
浮動小数点 checker は対象外です。CNOT は任意の異なる2本の wire 間で使用できる
ものとしています。

## ビルドと検査

```bash
lake exe cache get
lake --wfail build
rg -n --glob '*.lean' '\b(sorry|admit|axiom|unsafe)\b' QuantumCircuit QuantumCircuit.lean
```

closed example と API regression test は `QuantumCircuit/Tests.lean` に theorem として
配置しています。任意複素数 verifier に対する無理な `#eval` test は行いません。
