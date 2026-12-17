/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Basic
import Physlib.Units.Dimension
import QuantumInfo.ClassicalInfo.Prob
import Physics3.Core
import Physics3.M2.Basic
import Physics3.E1.Basic
import Physics3.M1.Basic
import Physics3.S15.Basic

/-!
# A file that checkimports must accept

Q1 requires M2 and E1, M2 requires M1, and M1 requires S15, so M1 and S15 are in the closure of Q1
and Q1 may import them. A volume may import narrow modules of Physlib and QuantumInfo.
-/
