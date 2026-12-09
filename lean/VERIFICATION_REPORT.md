# Quantum Johnson Block Designs — Lean 4 形式化与编译验证报告

本报告对应论文 *Optimal Quantum Johnson Block Designs: Orbit Decomposition, Steiner Supports, and Stability* 核心结构定理的 Lean 4 机械验证成果。

## 1. 验证环境与总览

- **Lean 工具链**：`leanprover/lean4:v4.20.0`（见 `lean-toolchain`）
- **数学库**：Mathlib `v4.20.0`（版本锁定见 `lake-manifest.json`）
- **代码规模**：10 个核心/验证模块 + 1 个根入口，共 **8,019 行** Lean 4 代码
- **编译结果**：`lake build` 退出码 `0`（0 error，0 warning；详见 `verification/build_output.txt`）
- **零捷径审查**：全文检索 `\b(sorry|admit|axiom|native_decide)\b` 结果为 **0 处匹配**（详见 `verification/hygiene_audit.txt`）
- **公理审计**：全部 25 个目标定理及数值健全性检验的 `#print axioms` 输出均严格为标准公理集 `[propext, Classical.choice, Quot.sound]` 的子集，无 `sorryAx`、无自定义公理（详见 `verification/axioms_audit.txt`）

---

## 2. 模块结构与定理映射（按论文重要性层级）

| 论文位置 | 重要性定位 | 模块文件 | Lean 形式化符号 |
| :--- | :--- | :--- | :--- |
| §2 基础定义 + Lemma 1 | 基础（群平均法沿用 Misawa） | `QuantumJohnson/Defs.lean` | `avgOp_comp_eq_top` |
| §2 Lemma 2 | 基础（点 $t$-传递性 $\Rightarrow$ 强度 $t$） | `QuantumJohnson/Defs.lean` | `QJData.hasStrength_of_pointTransitive` |
| §3 Theorem 3 | **推论级**（一般/中心迹界及 Steiner 支集等号刻画） | `QuantumJohnson/TraceBound.lean` | `trace_bound_general`, `trace_bound_general_eq_iff`, `trace_bound_central`, `trace_bound_central_eq_iff` |
| §3 逆命题（Misawa Prop 7.4） | 已有结果归属 Misawa | `QuantumJohnson/TraceBound.lean` | `central_of_steiner_hasStrength` |
| §4 有限群表示预备 | 同型分解与交换子代数定理 | `QuantumJohnson/Isotypic.lean` | `exists_isotypicDecomp`, `commutant_iff_exists_blockDiagComm` |
| §4 Theorem 4 | **框架级**（多轨道不变极小化、可达性、极小元结构、$\bigsqcup \mathbb{C}P^{a_{j\sigma}-1}$ 双射参数化） | `QuantumJohnson/MultiOrbit.lean` | `theorem4_lower_bound`, `theorem4_attained`, `theorem4_minimizer_structure`, `theorem4_minimizer_equiv` |
| §4 Proposition 5 | 框架级推论（点 $k$-传递情形极小值 $M d r_*$ 及 $r_* = 1$ 充要条件） | `QuantumJohnson/MultiOrbit.lean` | `proposition5_point_k_transitive` |
| §7.2 Lemma 8 | **主要新结果**前置引理（有限子域仿射直线几何与稳定子自由作用） | `QuantumJohnson/SubfieldLines.lean` | `lemma8_subfield_lines` |
| §7.2 Theorem 9 | **论文主要新结果**（有限子域直线强度 2 精确全空间与中心极小值） | `QuantumJohnson/SubfieldLines.lean` | `theorem9_subfield_lines`, `exists_unique_subfield_of_galoisField` |
| §7.1 Theorem 7 | 可选扩展（循环分划强度 1 精确极小值） | `QuantumJohnson/CyclicPartitions.lean` | `theorem7_cyclic_partitions` |
| §5 仿射两点族 | 可选扩展（素数幂 $q \ge 5$，复现 Misawa Thm 8.3 的 $q=5$ 情形） | `QuantumJohnson/AffineTwoPoint.lean` | `affine_two_point_design` |

其余支撑模块：
- `QuantumJohnson/MatrixPurity.lean`：半正定矩阵纯度不等式与秩一等号刻画、酉共轭不变性、非负实数平方和等号刻画。
- `QuantumJohnson/StandardComplement.lean`：标准补纤维空间 $V_B = \{z \in \mathbb{C}^{X \setminus B} \mid \sum z_x = 0\}$、维数 $v - k - 1$、稳定子不可约性与 `stdCompData` 构造。
- `QuantumJohnson/SanityChecks.lean`：定义层数值健全性检验与全部 25 个符号的 `#print axioms` 审查。

---

## 3. 明确未纳入范围的内容

严格依据任务说明（`BRIEF.md`），以下内容不在本次形式化范围内：
1. §6 Theorem 6（$\mathrm{PGL}_2$ 强度 3 构造）；
2. §8 Proposition 10 与 Theorem 11（Hilbert–Schmidt 稳定性定理）；
3. $(v=6, k=3, t=3)$ 尚未解决的最优值区间 $40 \le \mathrm{opt} \le 80$。

---

## 4. 陈述保真度与形式化选择说明

1. **纤维表示模型（`QJData`）**：将 $\bigoplus_{B \in \binom{X}{k}} \operatorname{End}(V_B)$ 形式化为带酉上循环 $U_g(B) \in U(\iota)$ 与不可约条件 $\mathcal{A}^G = \mathbb{C}\cdot 1$ 的矩阵代数族，并证明标准补模型 `stdCompData` 完整实例化该结构。
2. **正标量缩放归一化（`theorem4_minimizer_equiv`）**：论文 Eq. (8) 在正标量缩放等价下给出 $\bigsqcup_{(j,\sigma): n_j r_{j\sigma}=c_*} \mathbb{C}P^{a_{j\sigma}-1}$ 参数化；Lean 中通过规范截面 `D.hReal χ = 1` 固定正缩放因子，构造与依赖和 `Σ p, Projectivization ℂ (Fin (a p) → ℂ)` 的显式双射（`Equiv`）。
3. **无实例有限基数（`Nat.card`）**：在 `lemma8_subfield_lines` 的轨道数 $c$ 及 `exists_unique_subfield_of_galoisField` 中采用 `Nat.card`，保持定理陈述不依赖特定 `Fintype` / `Decidable` 实例，并在数值检验中桥接至 `Fintype.card`。

---

## 5. 定义层数值健全性检查（`QuantumJohnson/SanityChecks.lean`）

全部以下数值均由 Lean 内核直接证明（未使用 `native_decide`）：
- `sanity_Rt_values`：$R_1(9,3)=3,\; R_2(9,3)=12,\; R_3(9,3)=84,\; R_2(16,4)=20,\; R_1(6,3)=2,\; R_2(5,2)=10$。
- `sanity_h_one_v5_k2` / `sanity_h_one_v9_k3`：$h(1) = M d^2$ 在 $(5,2)$ 下为 $40$，在 $(9,3)$ 下为 $2100$。
- `sanity_subfield_q9_r3`（$q=9, r=3$）：全空间强度 2 极小值 **60**、中心极小值 **300**、支集 **12** / **84** 块、外轨道数 $c=1$。
- `sanity_subfield_q16_r4`（$q=16, r=4$）：全空间强度 2 极小值 **220**、中心极小值 **2420**、支集 **20** / **1820** 块、外轨道数 $c=1$。
- `v=9, k=3` 不同强度的数值（注意：强度 1 / 2 / 3 对应**彼此独立的强度约束问题**，低强度极小值并非对高强度极小值的改进）：
  - 强度 1（`sanity_v9_k3_strength1`）：极小值 **15** / 中心 **75**；
  - 强度 2（`sanity_subfield_q9_r3`）：极小值 **60** / 中心 **300**；
  - 强度 3 迹界（`sanity_v9_k3_strength3_bounds`）：一般下界 **420** / 中心可达界 **2100**。
- `sanity_v6_k3_strength1`（$v=6, k=3$ 强度 1）：极小值 **4** / 中心 **8**。
- `sanity_q5_k2_affine_two_point`（$q=5, k=2$ 强度 2，复现 Misawa Thm 8.3）：极小值 **20** / 中心 **40**。

---

## 6. 本地复现步骤

在已安装 `elan` / Lean 4 的环境中解压本包后，进入目录运行：

```bash
lake exe cache get
lake build
lake env lean QuantumJohnson/SanityChecks.lean
```

预期结果：`lake build` 以退出码 `0` 完成，且 `SanityChecks.lean` 打印的 25 条 `#print axioms` 均仅含 `[propext, Classical.choice, Quot.sound]`。
