# 奇异摄动 · Сингулярные возмущения · Singular perturbations

## 主题目录 · Тематический указатель · Contents by topic

编号链接到该主题的全部模块，题名链接到代表性 Lean 源码或示例。

Номер ведёт к списку модулей по теме, название — к исходному коду или примеру на Lean.

Follow a number for all modules on that topic, or a title for a representative Lean source file or example.

| № | 中文 | Русский | English |
|---:|---|---|---|
| [1](Topics.md#basic) | [指数估计、取值范围与函数空间][t1] | [Экспоненциальные оценки, область значений и функциональные пространства][t1] | [Exponential estimates, range bounds and function spaces][t1] |
| [2](Topics.md#nagumo) | [两点狄利克雷问题：上下解与折角][t2] | [Двухточечная задача Дирихле: верхнее и нижнее решения с изломами][t2] | [Two-point Dirichlet problem: upper and lower solutions with corners][t2] |
| [3](Topics.md#linear) | [固定 ε > 0 的传输问题：比较原理与周期解][t3] | [Задача сопряжения при фиксированном ε > 0: принцип сравнения и периодические решения][t3] | [Transmission at fixed ε > 0: comparison principle and periodic solutions][t3] |
| [4](Topics.md#physics) | [物理坐标中的热核、变分方程与一阶匹配][t4] | [Ядра теплопроводности, уравнения в вариациях и сращивание первого порядка в физических координатах][t4] | [Heat kernels, variational equations and first-order matching in physical coordinates][t4] |
| [5](Topics.md#heat) | [全直线热核与空间周期热核][t5] | [Ядро теплопроводности на прямой и пространственно-периодическое ядро][t5] | [Heat kernels on the line and spatially periodic heat kernels][t5] |
| [6](Topics.md#ode) | [标量常微分方程、多区域问题与渐近展开][t6] | [Скалярные ОДУ, задачи с несколькими областями и асимптотические разложения][t6] | [Scalar ODEs, problems with several regions and asymptotic expansions][t6] |
| [7](Topics.md#lv) | [Lyusternik–Vishik 边界层方法与残量估计][t7] | [Пограничный слой в методе Люстерника—Вишика и оценки невязки][t7] | [Lyusternik–Vishik boundary layers and residual estimates][t7] |
| [8](Topics.md#prototype) | [含参积分、变限积分求导与半轴层方程][t8] | [Интегралы с параметром, дифференцирование по переменному пределу и уравнения слоя на полуоси][t8] | [Parameter integrals, differentiation with moving endpoints and layer equations on the half-line][t8] |
| [9](Topics.md#residual) | [两侧的一阶残量估计与修正后的近似][t9] | [Оценка невязки первого порядка по обе стороны границы раздела и поправка к приближению][t9] | [First-order residual bounds on both sides of the interface and a corrected approximation][t9] |
| [10](Topics.md#second) | [二阶展开：各侧直到界面的系数估计与外部修正][t10] | [Разложение второго порядка: оценки коэффициентов вплоть до границы раздела и внешние поправки][t10] | [Second-order expansion: coefficient estimates up to the interface and outer corrections][t10] |
| [11](Topics.md#q0) | [二阶构造：半轴上的首项层函数 Q₀][t11] | [Построение второго порядка: главный член слоя Q₀ на полуоси][t11] | [Second-order construction: leading layer profile Q₀ on the half-line][t11] |
| [12](Topics.md#q1) | [一阶层修正 Q₁：参数导数与源项的极限表示][t12] | [Первая поправка Q₁ к профилю слоя: производные по параметрам и предельная формула для правой части][t12] | [First layer correction Q₁: parameter derivatives and a limit formula for the source term][t12] |
| [13](Topics.md#q2) | [二阶修正：层函数 Q₂ 与外部项 P₂][t13] | [Поправки второго порядка: функция слоя Q₂ и член внешнего разложения P₂][t13] | [Second-order corrections: layer profile Q₂ and outer term P₂][t13] |
| [14](Topics.md#finish) | [二阶匹配：同一参数区间内的界面斜率跳跃][t14] | [Сращивание второго порядка: скачки производной на границе раздела в общем интервале параметра][t14] | [Second-order matching: interface slope jumps on a common parameter interval][t14] |
| [15](Topics.md#legacy) | [早期独立模型与工具：周期映射、边界控制][t15] | [Ранние самостоятельные модели и методы: отображение за период и граничное управление][t15] | [Earlier independent models and tools: period maps and boundary control][t15] |
| [16](Topics.md#index) | [汇总导入与依赖接口][t16] | [Сводные модули импорта и интерфейсы зависимостей][t16] | [Aggregate imports and dependency interfaces][t16] |
| [17](Topics.md#parametric) | [含参分析与 Taylor 余项][t17] | [Анализ с параметрами и остаток Тейлора][t17] | [Parametric analysis and Taylor remainders][t17] |
| [18](Topics.md#reaction-diffusion) | [一维反应–扩散–对流][t18] | [Одномерная реакция–диффузия–конвекция][t18] | [One-dimensional reaction–diffusion–advection][t18] |

[t18]: ReactionDiffusion/README.md
[t17]: Parametric/README.md
[t1]: ../SingularPerturbation/Core.lean
[t2]: ../examples/Nagumo.lean
[t3]: ../examples/Use.lean
[t4]: ../examples/FirstOrderMatch.lean
[t5]: ../SingularPerturbation/Archive/Engines.lean
[t6]: ../SingularPerturbation/Branches/TikhonovCondition1.lean
[t7]: ../SingularPerturbation/Branches/LVBoundaryLayer.lean
[t8]: ../SingularPerturbation/FirstOrder/R4Move.lean
[t9]: ../examples/ResidualWindow.lean
[t10]: ../SingularPerturbation/ClosedSideTaylor.lean
[t11]: ../SingularPerturbation/SecondOrder/Rev128SecFamQ0.lean
[t12]: ../SingularPerturbation/SecondOrder/Rev128SecQ1BarLimit.lean
[t13]: ../SingularPerturbation/SecondOrder/Rev128SecP2Match.lean
[t14]: ../examples/SecondOrderStages.lean
[t15]: ../SingularPerturbation/Historical
[t16]: ../SingularPerturbation/Reuse.lean

## 单主题导入 · Импорт одной темы · Single-topic imports

[边值问题接口对照 · Условия краевой задачи · Boundary-value API](TwoPointBVP.md)。每段独立；каждый фрагмент независим; each snippet is standalone.

[常数障碍：端值 1、4 跨过反应项 `3−max(u,2)` 的折点 · Постоянные барьеры и нелинейная правая часть · Constant barriers with a switching reaction](../examples/ConstantBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.ConstantBarriers
#check TwoPointBVP.exists_solution_of_constant_barriers
```

[折角障碍：非零常源，上解在 `1/3` 处严格向下折 · Строгий излом верхнего барьера в `1/3` · Strict corner of the upper barrier at `1/3`](../examples/CornerBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.CornerBarriers
#check TwoPointBVP.exists_solution_of_corner_barriers
```

[离层指数估计：在移动中心外一致吸收 `ε⁻²` · Равномерная оценка вдали от подвижного центра · A tail bound uniform outside a moving strip](../examples/ExponentialTails.lean)

```lean
import SingularPerturbation.Estimates.ExponentialTails
#check SingPertCore.inv_pow_exp_away_le_pow
```

## 两个边值问题 · Две краевые задачи · Two boundary value problems

| 中文 | Русский | English |
|---|---|---|
| [Nagumo 示例][t2]：对 u″ = q(u) 的狄利克雷问题，q(z) = −z 时用常数障碍，q = 0 时用有折角的上下解。见[存在性定理的假设][nagumo]。 | [Примеры Нагумо][t2]: в задаче Дирихле для u″ = q(u) при q(z) = −z используются постоянные барьеры, при q = 0 — верхнее и нижнее решения с изломами. См. [условия теоремы существования][nagumo]. | [Nagumo examples][t2]: for the Dirichlet problem u″ = q(u), use constant barriers for q(z) = −z and upper and lower solutions with corners for q = 0. See the [existence hypotheses][nagumo]. |
| [抛物传输问题][t3]：固定 0 < ε ≤ E，在 `SideSmoothInputs` 假设下，给定有序上下障碍及所需梯度界，两障碍之间存在周期解。这不提供 ε → 0 时的一致误差估计。 | [Параболическая задача сопряжения][t3]: пусть 0 < ε ≤ E фиксировано и выполнены условия `SideSmoothInputs`. Если заданы упорядоченные барьеры и нужная оценка градиента, то между барьерами существует периодическое решение. Отсюда не следует равномерная оценка погрешности при ε → 0. | [Parabolic transmission problem][t3]: for fixed 0 < ε ≤ E, assume `SideSmoothInputs`. Given ordered barriers and the required gradient bound, there is a periodic solution between the barriers. This gives no uniform error estimate as ε → 0. |

[nagumo]: Nagumo.md

[修正后的近似 · Приближение с поправкой · Corrected approximation](../examples/CorrectedCenter.lean) · [全部 Lean 示例 · Все примеры на Lean · All Lean examples](../examples)

## 声明与检索 · Объявления и поиск · Declarations and search

- [139 条精选声明：按适用范围 · 139 избранных объявлений по области применимости · 139 selected declarations by scope](Selected.md)
- [36 条原型声明 · 36 объявлений из прототипов · 36 prototype declarations](Prototypes.md)
- [全部声明 · Все объявления · All declarations](../DECLARATIONS.tsv) · [模块与源码路径 · Модули и пути к исходным файлам · Modules and source paths](Modules.tsv)
- [数学出处 · Математические источники · Mathematical sources](MathematicalSources.md) · [结果与假设 · Результаты и предположения · Results and hypotheses](../REUSE.md)
- [按限定名检索 · Поиск по полному имени · Search by qualified name](../tools/find.py):

  ```sh
  python3 tools/find.py --exact DiplomJumpNagumo.nagumo_jump_end_to_end
  ```
