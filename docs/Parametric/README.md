# 含参分析 · Анализ с параметрами · Parametric analysis

```lean
import SingularPerturbation.ParametricAnalysis
#check SingularPerturbation.Parametric.contDiffOn_factorSolution
```

| 中文 | Русский | English | Lean |
|---|---|---|---|
| 有限区间上的含参积分；移动区间的仿射变换 | Интегралы с параметром; замена переменной на подвижном отрезке | Parameter integrals and affine changes of interval | [ParameterIntegral](../../SingularPerturbation/Analysis/ParameterIntegral.lean) · [MovingInterval](../../SingularPerturbation/Analysis/MovingInterval.lean) |
| 线性初值问题的积分因子 | Интегрирующий множитель для линейной задачи Коши | Integrating factors for linear initial-value problems | [LinearODE](../../SingularPerturbation/Analysis/LinearODE.lean) · [例 / Пример / Example](../../examples/ParameterDependentODE.lean) |
| 线性 Volterra 方程；给定非线性解族的参数正则性 | Линейное уравнение Вольтерра; гладкость заданного семейства нелинейных решений | Linear Volterra equations and smooth dependence of supplied nonlinear solutions | [LinearVolterra](../../SingularPerturbation/Analysis/LinearVolterra.lean) · [NonlinearVolterra](../../SingularPerturbation/Analysis/NonlinearVolterra.lean) · [例 / Пример / Example](../../examples/VolterraRegularity.lean) |
| 半轴尾积分、导数与衰减 | Хвостовые интегралы на полуоси, производные и убывание | Tail integrals, derivatives and decay on a half-line | [TailIntegral](../../SingularPerturbation/Analysis/TailIntegral.lean) · [HalfLineRegularity](../../SingularPerturbation/Analysis/HalfLineRegularity.lean) · [例 / Пример / Example](../../examples/HalfLineParameterEstimates.lean) |
| 有限 Taylor 复合的系数与线段余项 | Коэффициенты композиции и остаток Тейлора на отрезке | Coefficients of finite Taylor compositions and remainder on a segment | [TaylorComposition](../../SingularPerturbation/Analysis/TaylorComposition.lean) · [WeightedTaylorRemainder](../../SingularPerturbation/Analysis/WeightedTaylorRemainder.lean) |

[适用条件 · Условия применения · Hypotheses](Scope.md) · [模块目录 · Список модулей · Module list](../Topics.md#parametric) · [全部声明 · Все объявления · Declarations](../../DECLARATIONS.tsv).
