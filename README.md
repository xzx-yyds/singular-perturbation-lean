# 奇异摄动的 Lean 定理库

[三语目录 · Оглавление на трёх языках · Trilingual contents](docs/Contents.md)

这个库同时收录一维层剖面、标量边值问题、渐近展开和移动界面上的分段抛物传输问题。对两侧方程 `ε(uₓₓ−uₜ)=A uₓ+f`，已证结果包括一阶物理匹配、双开侧残量估计，以及**固定 ε 下、给定有序上下障碍和梯度界时的周期解存在性**。对常微分方程 `u''=q(u)`，另有从常数障碍或分段光滑函数障碍出发的二点边值存在定理。

## 含参分析

[参数积分、线性 ODE、Volterra 方程、半轴估计与有限 Taylor 复合](docs/Parametric/README.md)：包含定理的适用域、导入路径和可编译示例。线性 Volterra 解由积分算子构造；非线性正则性结论使用一族已经给出的解。

[Banach 空间分析扩展 · Анализ в банаховых пространствах · Banach-space analysis](docs/Parametric/README.md#banach-analysis)：线性 ODE、移动端点积分、Volterra 方程和半轴尾积分。

[一维反应–扩散–对流 · Одномерная реакция–диффузия–конвекция · One-dimensional reaction–diffusion–advection](docs/ReactionDiffusion/README.md)：移动界面几何、半轴层、比较原理及固定正系数下的线性周期传输。

## 找定理

- **按问题浏览**：[领域与模块目录](docs/Topics.md) 覆盖全部子模块，包括未列入精选的工具；[阶段结果与假设](REUSE.md) 解释物理匹配、余量、二阶构造的适用边界。[Nagumo 边值问题](docs/Nagumo.md) 列出两侧二阶导数和折角跳向的具体条件。
- **按清单浏览**：[139 条精选：按通用分析工具、规定方程类、论文模型专用区分](docs/Selected.md)、[36 条可导入的原型声明](docs/Prototypes.md) 均可直接跳转到相应源码行。历史限定名可能表示同一数学结论，声明数不是独立定理数。
- **按名字检索**：使用 Python 3 和随库的[查找脚本](tools/find.py)，无需安装依赖或编译。结果给出 `import`、相对源码行、来源编号及同领域用例。例如：

  ```sh
  python3 tools/find.py --exact DiplomPhysical.Pullback.FirstMatch.physical_first_order
  python3 tools/find.py jump_upper
  ```

  [全部声明](DECLARATIONS.tsv) 可按限定名筛选，`visibility=private` 表示模块内部辅助声明；[来源指纹](SOURCES.tsv) 以中性来源号与整源 SHA-256 区分 Lean 源版本；各自数学出处见[教材、课程与方法说明](docs/MathematicalSources.md)。指向当前发布树的路径见[模块表](docs/Modules.tsv)。

## 从自己的数据调用

每段都是独立的最小导入；点标题查看给出实际数据的用例。[两点边值定理的逐项假设和新旧签名](docs/TwoPointBVP.md)。新名只整理已有定理，不是新的数学结果。

[常数障碍：端值 1、4 跨过反应项 `3−max(u,2)` 的折点](examples/ConstantBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.ConstantBarriers
#check TwoPointBVP.exists_solution_of_constant_barriers
```

[折角障碍：非零常源，上解在 `1/3` 处严格向下折](examples/CornerBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.CornerBarriers
#check TwoPointBVP.exists_solution_of_corner_barriers
```

[离层指数估计：在移动中心外一致吸收 `ε⁻²`](examples/ExponentialTails.lean)

```lean
import SingularPerturbation.Estimates.ExponentialTails
#check SingPertCore.inv_pow_exp_away_le_pow
```

## 可直接调用的结果

| 需要什么 | 应用和边界 |
|---|---|
| 解算子或折角障碍给二点边值解 | [常系数和严格折角两例](examples/Nagumo.lean) 应用 `DiplomP2mono.nagumo_monotone_end_to_end` 与 `DiplomJumpNagumo.nagumo_jump_end_to_end`。非线性 `q` 全局连续且反序，合法区间上有界，还须验证障碍条件。该结果没有非线性解唯一性。 |
| 匹配的一阶物理剖面 | [从 `Inputs` 提取](examples/FirstOrderMatch.lean)同一组 `Fixed` 剖面，以及满足 `PhysicalMatched` 的界面与两侧修正。它不是 PDE 解的误差估计。 |
| 共同小参数窗口与修正中心 | [125：右侧估计](examples/ResidualWindow.lean) 从 `both_sides_residual_uniform_bound` 的同一窗口取出右开侧 `Cε` 界；[126：修正中心](examples/CorrectedCenter.lean) 取得 `CorrectedCenterTarget`。二者均需 `Inputs`、同一 `Fixed` 和双闭侧的 `StrictSideMargin`。绝对残量小不提供上下障碍所要求的符号。 |
| 二阶剖面与界面跳量 | [128：同一代表、真实源商极限与双号跳](examples/SecondOrderStages.lean)；包括 `finalPieces_exists_familyLaws`、`finalPieces_center_matching_cubic` 及 `finalPieces_jump_upper/lower`。需按定理给出闭盒 C⁴ 输入、固定剖面以及相应的严格余量；最终近射线外障碍值 jet 不是整个非线性余项。 |
| 线性唯一性、比较与条件周期解 | [原版消费入口](examples/Use.lean) 保留。`d2_complete` 给满足阻尼/漂移与数据条件的线性周期传输解、梯度界和闭带唯一性；`d4_complete` 是比较定理而不是造解；`d3_exists_trapped_of_barriers` 在固定 `0<ε≤E` 的 `SideSmoothInputs`、`OrderedBarrierPair` 和 `BarrierGradientBound` 下产出被夹住的周期解，不推出非线性唯一性。 |
| 其他基础工具 | [全线热方程常初值](examples/ArchiveHeat.lean)、[周期一致负间隙](examples/PrototypeGap.lean)、[LV 四阶常系数模型与边界观测](examples/LegacyBranches.lean)。另有 Tikhonov 型条件收敛、半轴响应唯一性、指数包络、周期映射、闭状态区间触边反例等，见领域目录。 |

## 导入和离线复建

```lean
import SingularPerturbation

#check @Rev129PeriodicTransmission.d3_exists_trapped_of_barriers
#check @DiplomPhysical.Pullback.FirstMatch.physical_first_order
```

也可只导入所需子模块。库沿用首版的 Lean 4.35.0 和锁文件中的九个 Git 修订，唯一直接依赖是 mathlib。先在未放入 `.lake/` 的纯源码树核验清单，再在独立工作副本中构建。离线运行需要已安装的指定工具链和与 `lake-manifest.json` 匹配的依赖检出及其编译缓存；本库从空的 `.lake/build` 开始，不要使用原项目的 `.olean`，不要更新锁。

```sh
python3 tools/check_tree.py          # 纯源码包；Git 检出请加 --checkout
# 校验后，在工作副本中放好锁定的 .lake/packages/，再执行：
lake build
lake env lean examples/Use.lean
lake env lean examples/Nagumo.lean
lake env lean checks/Axioms.lean
# 运行其余用例及显式公理查询；任一失败立即退出
for f in examples/*.lean checks/*.lean; do lake env lean "$f" || exit 1; done
```

`checks/Axioms.lean` 检查本包环境常量的传递公理是否都属于 `propext`、`Classical.choice`、`Quot.sound`；不符合即报错。发布文件只列源码、文档和索引，不带第三方缓存、失败草稿、未完成证明或历史审核日志。`SHA256SUMS` 覆盖发布文件但不包含自身，校验应在未构建的源码副本运行。

## 尚未证明

数据结构或以其他定理为前提的归约不能代替构造。由同一物理数据和二阶代表控制近区的完整非线性余项，再拼接三区有符号残量、构造同一对障碍和所需梯度界，仍是开放步骤。因此尚不能从原始方程数据推出一般的 `Cε²` 一致逼近，更不能推出任意阶误差或任意初相位在同一对障碍上的全未来吸引。部分闭状态区间触边的数据甚至不容许周期解；有关反例不是对具有严格正余量数据的否定。

## 许可与引用

- **版权归属**：`Copyright 熊祝萱 (Zhuxuan Xiong)`
- **开源协议**：采用 [Apache License 2.0](LICENSE)。
- **学术引用**：见根目录 [CITATION.cff](CITATION.cff)（也可使用 GitHub 页面右侧的 Cite this repository）。
