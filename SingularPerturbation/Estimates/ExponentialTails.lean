/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Core

/-! # Exponential tails away from a layer

For `ε → 0⁺`, the following declarations give eventual bounds without choosing a
cutoff explicitly:

* `SingPertCore.exp_neg_div_le_pow_main`: `exp (-(c/ε)) ≤ ε^N` for `c > 0`.
* `SingPertCore.exp_envelope_away_uniform`: the exponential bound holds uniformly
  for `|x| ≥ d` with a fixed `d > 0`.
* `SingPertCore.inv_pow_exp_away_le_pow`: the same conclusion with the factor `ε⁻ᵏ`.

These are the existing declarations in `Core`, not new theorems. This topic import
also makes the transitive imports of `Core` available. No equation or profile data
are needed to apply the estimates.
-/
