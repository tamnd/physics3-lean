/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib
import Physlib
import PhyslibAlpha.Basic
import Physics3.M2.Basic
import Physics3.A1.Basic
import Physics3.Exercises.M1.Ch12Orbits

/-!
# A file that checkimports must reject

M1 imports the whole of Mathlib, the whole of Physlib, a module of PhyslibAlpha, the volume M2
that needs M1, the volume A1 that M1 does not require, and an exercise file. Each import breaks a
rule, so `checkimports` reports six problems.
-/
