# 奇异摄动：分段抛物传输问题的 Lean 结果

给定移动界面 `x₀(t)` 和正周期 `T`，在空间区间 `[-1,1]` 上考虑两侧方程

\[
  \varepsilon(u_{xx}-u_t)=A^\pm(u,x,t,\varepsilon)u_x+f^\pm(u,x,t,\varepsilon).
\]

**这个库给出固定正 ε 下的条件周期存在性**：如果两侧系数和边界满足 `SideSmoothInputs`，且已经给出同一对有序上下障碍及其空间梯度界，那么存在一个满足 Dirichlet 边界条件、始终夹在这对障碍间的周期解。这里没有从原始数据构造障碍，也不主张非线性解唯一。闭带上连续，开条带上空间一阶连续，两侧开域分别为抛物 `C²,¹`；没有断言二阶空间导数穿过界面连续。

## 使用

工具链由 `lean-toolchain` 固定为 Lean 4.35.0；唯一直接外部包是 mathlib，直接和传递 Git 修订均写入 `lake-manifest.json`。在项目根、使用已安装的指定工具链及对应依赖运行：

```sh
lake build
lake env lean examples/Use.lean
lake env lean checks/Axioms.lean
```

第一次在没有依赖的机器上执行 Lake 可能需要联网。**离线复建**：先备好所锁定的九个依赖检出（可带与同一工具链匹配的 mathlib 及传递库编译缓存），在新的工作副本中放到 `.lake/packages/`，从空的本库构建目录运行以上命令。不要复制任何旧项目的 `.olean`，也不需要额外的本地库、修改 `LEAN_PATH` 或更新锁。校验发布文件：`shasum -a 256 -c SHA256SUMS`。用于日常消费时只需 `import SingularPerturbation`，也可只导入某个子模块。

[消费示例](examples/Use.lean) 实际用 `d3_complete.periodic_exists_trapped` 取出解和闭带不等式，用 `d2_complete.solve_unique` 比较两个给定的线性解，并将离层估计实例化到具体指数。

## 结果导航

| 入口 | 输入与输出 |
|---|---|
| `Rev129PeriodicTransmission.d2_complete` | 移动界面 `C¹`、周期端值 `C²`；两侧有界可测周期源和漂移，开侧内盒满足抛物 Hölder；`λ>0` 且 `2Bdr ≤ √λ`。给线性阻尼周期解、显式 `GradEstimate` 及闭条带 `EqOn` 唯一性。|
| `Rev126ReviewPlanD4.d4_complete` | 两侧线性符号、界面导数跳向、边界/初始迹与相应系数界，给初边值及周期比较、非线性比较和障碍夹逼。阻尼周期分支用正零阶条件；周期加权分支还需给定权函数。夹逼本身不是造解。|
| `Rev129PeriodicTransmission.d3_complete` | `0<ε≤E`，`SideSmoothInputs`（含闭盒侧系数 `C¹` 和周期性）、`OrderedBarrierPair`、`BarrierGradientBound`；得到同一个 `PeriodicSolution` 和 `Trapped`。证明的保序及不变区间调用 D4。其移位常数和梯度估计可以依赖 ε。|
| `Rev129PeriodicTransmission.G_dx_L1_le` | 正时刻的一维 Dirichlet 镜像核，一阶空间导数的积分界；区别于全线 Gaussian 质量归一。`Rev129D2Probes` 另含动界面例、折角及共振等边界检查。|
| `SingPertCore.*` | 37 条核心声明：离层指数胜幂、正缓冲留域、单位斜率消跳、`M>σ` 时的余项吸收、周期映射/收缩、显式阻尼模态、仿射观测反演和零端连续函数空间。周期映射需要给定演化及重启恒等式，不能替 PDE 构造演化。|
| `DiplomPhysical.RangeAudit.{data_conditions,no_periodic_solution,no_barriers}` | 同一数据满足形式化的 `Conditions`，但闭状态区间触边时，对 `0<ε<1/100` 无本库意义的周期解，亦无有序障碍；不是否定所有有正余量的情形。|
| `DiplomPhysical.Pullback.HalfLineResponse.decaying_response_unique` | 在给定系数、强迫、衰减及初端条件下识别半轴线性响应；不延拓到全轴。|
| `DiplomP2l.vector_tikhonov_convergence`、`DiplomP2s.pdComposite_limit`、`DiplomP2r.weightedFlux_decomposition` | 给定层的指数界和误差分解，在离初层区得到向量误差界；有限个正松弛率的标量解在固定 `t>0` 的极限；加权通量的代数恒等式。不是周期 PDE 可解性。|
| `Rev128SecondOrderBarrier.frozen_limit_of_split`、`finalSide_taylor3_bound`、`finalSide_taylor2_direct`、`finalSide_taylor1_primitive` | 右侧 Peano 商要有真实极限，不是仅给 `limUnder` 的数值。闭侧 Taylor 要同一侧上的连续导数字段、内部真导数、导数界和合法线段，并保留 `SecondBarrierInputsC4`。这里是逐线段估计，不是近区保尾残量。|

## 范围以外

| 阶段 | 数学状态及此版边界 |
|---|---|
| 移动闭侧正则性与一阶物理匹配（至 424） | 原工程有从物理输入选定匹配剖面的 `physical_first_order`；本版取半轴唯一性、物理域及 D4 所用输入接口，未打包整条联合正则性及一阶匹配构造。不能由 `Inputs` 数据类型单独取得这些结论。|
| 双侧一阶残量（125）/修正中心（126） | 原结果分别给双开侧绝对残量一致 `O(ε)`，及同窗修正中心合法性、`O(ε²)` 差等；还需 `Inputs`、同一 `Fixed`、两闭侧 `StrictSideMargin`。这两个端点及它们的完整上游证明未打包；绝对值小也不给上下障碍残量符号。|
| 二阶障碍（128） | 本版保留 `C⁴→Simple` 的单向投影、Peano 商和闭侧 Taylor 工具。原有非齐次 Q₀、Q₂/P₂、Q₁Bar 阶段律（`c4StagePack_exists_Q1BarStageLaws`）、正 δ 与族律（`finalPieces_exists_familyLaws`）、中心三次匹配（`finalPieces_center_matching_cubic`）及跳量符号（`finalPieces_jump_upper/lower`）需要额外的剖面、严格内点及更长的证明链，未作为可导入的构造交付。`Simple` 的 `f∈C³` 不能反向升为 `C⁴`。|
| PDE 定理一/二 | 从同一物理数据构造完整二阶障碍、梯度、三区有符号残量和闭带对齐仍缺。固定 ε 条件存在不推出相对于 `U₁` 的一致 `Cε²`，更非任意阶误差。亦未证明任意初相位下同一解和同一障碍对的全未来稳定/吸引。|

[声明索引](DECLARATIONS.tsv) 按 Lean 限定名对应发布模块、源文件编号与原行；[来源表](SOURCES.tsv) 给出相对路径与整源 SHA-256。这里只包含选定的声明、证明及其依赖；编译日志、旧构建产物和工作通信不属于库。
