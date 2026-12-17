/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Elab.Command

/-!
# The attribute `book`

`@[book "thm:energy-conservation"]` ties a declaration to a label of the handbook. The label has
the form `kind:slug`. The kind is one of `law`, `mod`, `def`, `der`, `thm`, `prop`, `lem`, `cor`,
`alg` and `exr`: the label prefixes of the handbook for the blocks that can have a tie. The slug
has lower case letters, digits and hyphens, as `energy-conservation`.

The attribute is a parametric attribute: an environment extension that stores one label for each
declaration and exports it with the module. The program `lake exe bookexport` reads the labels of
all imported modules and writes `book.json`.

An attribute that `initialize` registers works in the modules that import this module, not in this
module itself. So each volume imports `Physics3.Core`, and the tests are in `Physics3Test`.
-/

namespace Physics3

open Lean

namespace Book

/-- The kinds of label, the part before the colon. -/
def labelKinds : List String :=
  ["law", "mod", "def", "der", "thm", "prop", "lem", "cor", "alg", "exr"]

/-- A slug is not empty, has only lower case ASCII letters, digits and hyphens, and does not
start or end with a hyphen. -/
def isSlug (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isLower || c.isDigit || c == '-') &&
    !s.startsWith "-" && !s.endsWith "-"

/-- A label is `kind:slug`, with a kind of `labelKinds`. -/
def isLabel (s : String) : Bool :=
  match s.splitOn ":" with
  | [k, slug] => labelKinds.contains k && isSlug slug
  | _ => false

/-- The namespaces whose declarations may carry `@[book]`: `Physics3` for the libraries and
`Physics3Test` for the tests. -/
def mayCarryLabel (decl : Name) : Bool :=
  (`Physics3).isPrefixOf decl || (`Physics3Test).isPrefixOf decl

/-- Reads the label of a `book` attribute and checks its form. -/
def getLabel (stx : Syntax) : AttrM String := do
  let some s := stx[1].isStrLit?
    | throwErrorAt stx "expected a label in quotes, as `@[book \"thm:energy-conservation\"]`"
  unless isLabel s do
    throwErrorAt stx[1] "`{s}` is not a book label: write `kind:slug`, with a kind of \
      {", ".intercalate labelKinds} and a slug of lower case letters, digits and hyphens"
  return s

/-- The axioms that the main libraries may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that holds the declaration `n`, for a declaration of an imported module. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun idx => env.header.moduleNames[idx.toNat]!

/-- The place of a module in the package: its library and its volume. The library is
`Physics3Core`, the code of a volume, `Exercises`, `Solutions` or `Physics3Test`. The volume is the
code of the volume, also for exercises and solutions, or empty. A module outside the package
gives `none`. -/
def placeOf (m : Name) : Option (String × String) :=
  match m.components.map (·.toString) with
  | ["Physics3", "Exercises"] => some ("Exercises", "")
  | ["Physics3", "Solutions"] => some ("Solutions", "")
  | "Physics3" :: "Exercises" :: v :: _ => some ("Exercises", v)
  | "Physics3" :: "Solutions" :: v :: _ => some ("Solutions", v)
  | "Physics3" :: "Core" :: _ => some ("Physics3Core", "")
  | "Physics3" :: v :: _ => some (v, v)
  | "Physics3Test" :: _ => some ("Physics3Test", "")
  | _ => none

end Book

/-- `@[book "thm:energy-conservation"]` ties a declaration to a label of the handbook. -/
syntax (name := book) "book " str : attr

/-- The labels of the declarations that carry `@[book]`. -/
initialize bookAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `book
    descr := "ties a declaration to a label of the Physics 3.0 handbook"
    getParam := fun decl stx => do
      unless Book.mayCarryLabel decl do
        throwError "only a declaration in the namespace `Physics3` can carry `@[book]`"
      Book.getLabel stx }

end Physics3
