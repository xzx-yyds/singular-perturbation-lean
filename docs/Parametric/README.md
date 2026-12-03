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

<a id="banach-analysis"></a>

## Banach 空间分析扩展 · Анализ в банаховых пространствах · Banach-space analysis

| 中文 | Русский | English | Lean |
|---|---|---|---|
| 闭区间上时变标量系数的线性初值问题：常数变易、存在、唯一与重启。 | Линейная задача Коши со скалярным переменным коэффициентом на отрезке: вариация постоянных, существование, единственность и смена начального момента. | Linear initial-value problem with a time-dependent scalar coefficient on a closed interval: variation of constants, existence, uniqueness and restart. | [BanachLinearODE](../../SingularPerturbation/Analysis/BanachLinearODE.lean) |
| 一般实赋范空间中双变限 Lebesgue 区间积分的 `Cⁿ` 正则性；端点可以相交或重合。 | Гладкость `Cⁿ` интеграла Лебега с двумя переменными пределами для вещественных нормированных пространств; пределы могут пересекаться или совпадать. | `Cⁿ` regularity of two-moving-endpoint Lebesgue interval integrals in real normed spaces, including crossing or coincident endpoints. | [MovingEndpointIntegral](../../SingularPerturbation/Analysis/MovingEndpointIntegral.lean) |
| 连续算子值三角核的 Volterra 第二类方程：阶乘界与无小范数条件的 Neumann 逆。 | Уравнение Вольтерра второго рода с непрерывным операторным ядром на треугольнике: факториальная оценка и обратный оператор в виде ряда Неймана без условия малости нормы. | Second-kind Volterra equations with continuous triangular operator-valued kernels: factorial bounds and a Neumann inverse with no small-norm assumption. | [BanachVolterra](../../SingularPerturbation/Analysis/BanachVolterra.lean) |
| 右、左半轴尾积分的端点单侧导数与内点导数；多项式–指数函数右尾的同率上界。 | Односторонние производные на концах и обычные производные во внутренних точках хвостовых интегралов на правой и левой полуосях; оценка правого полиномиально-экспоненциального хвоста без потери показателя. | Endpoint one-sided derivatives and interior derivatives of right and left half-line integrals; a right polynomial–exponential tail bound with no loss of exponential rate. | [ImproperTailFTC](../../SingularPerturbation/Analysis/ImproperTailFTC.lean) · [PolyExpTailBounds](../../SingularPerturbation/Analysis/PolyExpTailBounds.lean) |

[例 / Пример / Example](../../examples/BanachAnalysis.lean) · [公理核验 / Проверка аксиом / Axiom checks](../../checks/BanachAnalysisAxioms.lean).

[适用条件 · Условия применения · Hypotheses](Scope.md) · [模块目录 · Список модулей · Module list](../Topics.md#parametric) · [全部声明 · Все объявления · Declarations](../../DECLARATIONS.tsv).
