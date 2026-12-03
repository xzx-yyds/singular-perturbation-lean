# 一维反应–扩散–对流 · Одномерная реакция–диффузия–конвекция · One-dimensional reaction–diffusion–advection

```lean
import SingularPerturbation.ReactionDiffusion
#check SingularPerturbation.ReactionDiffusion.residual_stretch_exact
#check SingularPerturbation.ReactionDiffusion.Comparison.periodic_damped_on
#check SingularPerturbation.ReactionDiffusion.LinearPeriodic.existsUnique_linearPeriodic
```

| 中文 | Русский | English | Lean |
|---|---|---|---|
| 任意有序空间区间内的周期移动界面：一致间距、仿射归一化、拉伸坐标求导与残量恒等式。 | Периодическая подвижная граница раздела на произвольном отрезке: равномерный отступ от концов, аффинная нормировка, производные и тождество для невязки в растянутых координатах. | Periodic moving interface on an arbitrary spatial interval: uniform clearance, affine normalization, derivative scaling and an exact stretched-coordinate residual identity. | [GeometryAndScaling](../../SingularPerturbation/ReactionDiffusion/GeometryAndScaling.lean) |
| 外解条件、相积分、半轴层存在与匹配、参数变分和线性层估计；界定周期解、初边值解与障碍对。 | Условия для внешнего решения, фазовые интегралы, существование и сращивание слоёв на полуосях, вариации по параметрам и оценки линейного слоя; определения решений и пар барьеров. | Outer equations, phase integrals, half-line layer existence and matching, parameter variations and linear-layer estimates; predicates for solutions and barrier pairs. | [PipelineContracts](../../SingularPerturbation/ReactionDiffusion/PipelineContracts.lean) |
| 两侧线性初边值比较、阻尼或带权周期比较，以及满足相应有界性、正则性、界面跳向和状态区间条件的非线性夹逼。 | Линейное сравнение для начально-краевой задачи, периодическое сравнение с затуханием или весом, а также нелинейные барьерные оценки при указанных условиях ограниченности, гладкости, знака скачка и диапазона значений. | Linear initial-boundary comparison and damped or weighted periodic comparison; nonlinear barrier enclosures under the stated bounds, regularity, jump sign and state-range conditions. | [ComparisonDefs](../../SingularPerturbation/ReactionDiffusion/ComparisonDefs.lean) · [LinearComparison](../../SingularPerturbation/ReactionDiffusion/LinearComparison.lean) · [NonlinearComparison](../../SingularPerturbation/ReactionDiffusion/NonlinearComparison.lean) |
| 固定正扩散与时间系数、正阻尼下的周期线性 Dirichlet 传输：存在、条带上唯一及空间梯度估计。 | Периодическая линейная задача сопряжения Дирихле при положительных коэффициентах диффузии, времени и затухания: существование, единственность на полосе и оценка пространственной производной. | Periodic linear Dirichlet transmission with positive diffusion, time and damping coefficients: existence, uniqueness on the strip and a spatial-gradient bound. | [LinearPeriodicDefs](../../SingularPerturbation/ReactionDiffusion/LinearPeriodicDefs.lean) · [LinearPeriodicPullback](../../SingularPerturbation/ReactionDiffusion/LinearPeriodicPullback.lean) |

线性存在性需要 `C¹` 周期界面、`C²` 周期边值、可测有界的分侧周期数据、两侧内部局部抛物 Hölder 正则性及 `2 Bdr ≤ √(ν λ)`；唯一性只在物理条带上断言。比较定理不自动构造非线性解或障碍对。

Для линейной теоремы существования требуются периодическая граница раздела класса `C¹`, периодические данные Дирихле класса `C²`, измеримые ограниченные периодические данные по обе стороны, локальная параболическая гёльдеровость внутри каждой стороны и `2 Bdr ≤ √(ν λ)`. Единственность утверждается только на физической полосе. Теоремы сравнения сами по себе не строят нелинейных решений или барьеров.

Linear existence assumes a `C¹` periodic interface, `C²` periodic boundary data, measurable bounded periodic side data with local interior parabolic Hölder regularity on each side, and `2 Bdr ≤ √(ν λ)`. Uniqueness is on the physical strip. The comparison results do not construct nonlinear solutions or barrier pairs.

[例 / Пример / Example](../../examples/ReactionDiffusion.lean) · [公理核验 / Проверка аксиом / Axiom checks](../../checks/ReactionDiffusionAxioms.lean) · [全部声明 / Все объявления / Declarations](../../DECLARATIONS.tsv).
