# Green 第 27 题的 Lean 4 证明

*The minimum size of sets with no unique sums*

[统一入口](Green27.lean) · [主定理](Green27/Main.lean) · [公理与定理签名](Audit.lean)

## 结论

[定理 1.1](Green27/Main.lean)中的常数在素数或群之前选定。对每个奇素数 $p$，有
$$
  c(\log p)^2\le m(p)\le C(\log p)^2,\qquad c,C>0.
$$
对任意非平凡有限奇阶阿贝尔群，把 $p$ 换成群阶的最小素因子即可。[沿素数的表述](Green27/Order.lean)将 $m$ 写成实数下确界，并给出 Mathlib 中的双边数量级关系 $m=\Theta((\log p)^2)$。最佳常数和比值是否收敛仍属第 9 节的问题。

| 论文结论 | Lean 声明 | 范围 |
| --- | --- | --- |
| 定理 1.1 | `Green27.group_order` | 任意类型层级的非平凡有限奇阶阿贝尔群 |
| 定理 1.1 | `Green27.prime_order` | 每个 $p\ge3$ 的素数 |
| 沿素数的数量级 | `Green27.green_27` | `realMinimum =Θ[primesAtTop] (fun p : ℕ => (Real.log p)^2)` |
| 定理 8.1 | [`Green27.seed_theorem`](Green27/SeedTheorem.lean) | $b\ge2$，素数 $p>\max(3,b)$ |
| 推论 8.2 | [`Green27.ternary_corollary`](Green27/SeedTheorem.lean) | $T=\log_3p$，上界为 $T^2/2+2T\sqrt T+2000T$。三元种子和集下界适用于 $p>3$ |
| 边界值 | [`Green27.prime_three`](Green27/Equivalence.lean) | $m(3)=M_3(3)=3$ |

## 定义与量词

[`NoUniqueSums`](Green27/Basic.lean)要求每对加数都有另一对等和加数。允许对角项 $(x,x)$，交换两个位置不产生新表示。[`minimum`](Green27/Extremal.lean)在基数至少为二的可行集上取自然数下确界。`group_spec` 和 `prime_spec` 给出取到该下确界的集合。`realMinimum_eq` 证明在每个奇素数上，实数下确界与自然数最小值转成实数的结果相同。

[有序表示数](Green27/Equivalence.lean)用函数 `Fin b → A` 枚举允许重复的有序元组。`nu` 在 $bA$ 上取表示数的最小值。`noUniqueSums_iff_nu` 证明在奇阶群中无唯一和恰好等价于 $\nu_2(A)\ge3$。`diagonal_iff_nu` 则把种子条件化为 $\nu_b(A)\ge2$。`minimum_eq_ordered`、`seedMin_eq_ordered`、`sumsetMin_eq_ordered` 将三项极值直接换成有序表示数的定义。

## 证明入口

[`hasTraces`](Green27/Main.lean)构造第 4 至 6 节所需的全部数据。[`group_order_of_traces`](Green27/Bridge.lean)把这些数据代入长和集计数。[`group_order` 和 `prime_order`](Green27/Main.lean)的定理签名只含论文中的量词与条件。

| 位置 | 关键文件与作用 |
| --- | --- |
| 第 2 节 | [规范表示](Green27/Canonical.lean)、[群阶归约](Green27/Reduction.lean)、[长度选择](Green27/Scale.lean)、[离开矩形的行](Green27/Rectangle.lean)、[制表与首批标记](Green27/FirstList.lean) |
| 第 3 节 | [平稳转移](Green27/Walk.lean)、[多轮覆盖](Green27/Plant.lean)、[频率带](Green27/Frequency.lean) |
| 第 4 节 | [支撑抽样与条件互信息](Green27/EntropyOutput.lean)、[伙伴路径](Green27/EntropyExperiment.lean)、[有号和集](Green27/EntropySigned.lean)、[两类熵估计](Green27/EntropyStage.lean) |
| 第 5 节 | [初始分组](Green27/Connection.lean)、[共同抽样](Green27/GroupingSample.lean)、[混合输出](Green27/GroupingMixed.lean)、[全部分支](Green27/GroupingBuild.lean) |
| 第 6 节 | [单轮消元](Green27/DeferredUpdate.lean)、[六个阶段与降序消元](Green27/DeferredAll.lean)、[最终表示](Green27/DeferredTrace.lean)、[系数界](Green27/Lengths.lean) |
| 第 7 节 | [同层代入](Green27/Summation.lean)、[有限层求和](Green27/Ledger.lean)、[尾和](Green27/Dyadic.lean)、[各类输出的统一估计](Green27/Complete.lean) |
| 第 8 节 | [构造](Green27/Progressions.lean)、[三元转移](Green27/Ternary.lean)、[加权团与多重集计数](Green27/Clique.lean)、[极值与显式界](Green27/SeedTheorem.lean) |

## 与正文的技术差异

正文的矩形引理在 $\log P>2K$ 时引用 Lev 的整化定理。形式化在 $\log P>4K$ 时用循环坐标、抽屉原理和递归取最大值证明所需的唯一交叉和。其余区间由 $\log P\le4K\le8\sqrt n$ 直接处理。两种证明给出相同的数量级。

实际合并时，每个被消去的块只沿一条边移动。正文将单轮的系数增长估计为至多 5 倍。Lean 在代入时使用较宽的 9 倍界，仍给出与截止层无关的多项式次数。抽样率在形式化中取 $1/\lceil n^{0.15}\rceil$，在稠密情形的每个公共邻域中保留固定数量的伙伴。取整和相关代价见[参数估计](Green27/Parameters.lean)与[轮数估计](Green27/RoundBudget.lean)。

## 本地复核

工程使用 Lean v4.35.0 与 Mathlib v4.35.0。在含有 `lakefile.toml` 的目录中运行下列命令。已备好本地依赖时，可直接使用 `--no-cache` 构建。

```sh
lean --version
lake --no-cache build
git -C .lake/packages/mathlib describe --tags --exact-match HEAD
lake --no-cache env lean Audit.lean
lake --no-cache env leanchecker --verbose Green27.Main Green27.Order Green27.Equivalence Green27.SeedTheorem
```

[版本文件](lean-toolchain)与[依赖清单](lake-manifest.json)锁定版本。编译缓存保留在本机 `.lake` 中，Git 只保存源码与版本信息。`Audit.lean` 展开题设和关键定理签名，并用 `#print axioms` 列出传递公理依赖。主定理、种子定理、三元推论与题设等价性均只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 与既有结果的对照

[对照模块](Green27/Comparison.lean)比较无序加数对与二元多重集的定义，并单独核验 He 的下界 $c(\log p/\log\log p)^2$。在同一目录运行 `lake --no-cache build Green27.Comparison` 即可单独构建。主定理的导入链独立于该对照模块。所用源码版本、许可和适配范围见 [NOTICE](NUSLean/NOTICE) 和 [LICENSE](NUSLean/LICENSE)。
