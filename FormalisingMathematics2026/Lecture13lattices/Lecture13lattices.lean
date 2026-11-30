/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Kevin Buzzard, Bhavik Mehta
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Lecture 13: Lattices
-/

set_option linter.style.longLine.maxLineLength 80 -- for lectures

@[expose] public section

/-
While order theory itself is a rather specialized area of mathematics,
order-theoretic concepts are implicitly used throughout all mathematics.
The same is true in mathlib, except that now formalization forces us
to be more explicit with these appearances of order theory.

Mathlib has a well-developed order hierarchy, parallel to the other
hierarchies such as the algebraic hierarchy. This lecture will survey
some of the more prominent order-theoretic notions and their use.

A preorder is a type equipped with a `≤` relation satisfying the axioms
* `le_refl : a ≤ a`
* `le_trans : a ≤ b → b ≤ c → a ≤ c`

Preorders also come with a `<` relation satisfying `a < b ↔ a ≤ b ∧ ¬ b ≤ a`.
-/

#check Preorder

/-
More common are partial orders which are preorders satisfying the further axiom
* `le_antisymm : a ≤ b → b ≤ a → a = b`
-/

#check PartialOrder

/-
Prerders, however, are the natural setting for transivity arguments.
The relevant tactics include `grw` and `calc`.
-/

example {α : Type*} [Preorder α] {a b c : α}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  calc a ≤ b := hab
    _ ≤ c := hbc

example {α : Type*} [Preorder α] {a b c : α}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  grw [hab, hbc]

/-
Some examples of partial orders include `ℝ`, `Set α`, and `Subgroup G`,

A linear order is a partial order satisfying the axiom
* `le_total : a ≤ b ∨ b ≤ a`

Linear orders come with a `min` and `max` function defined by
* `min a b = if a ≤ b then a else b`
* `max a b = if a ≤ b then b else a`
-/

#check LinearOrder

/-
More commonly, it may not be the case that every pair of elements in a
partial order will be comparable, but it may at least be the case that
every pair of elements has a least upper bound and a greatest lower bound.
This gives rise to the notion of a lattice. More precisely, a lattice is
a partial order with operations `⊔` and `⊓` satisfying the axioms
* `le_sup_left : a ≤ a ⊔ b`
* `le_sup_right : b ≤ a ⊔ b`
* `sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c`
* `inf_le_left : a ⊓ b ≤ a`
* `inf_le_right : a ⊓ b ≤ b`
* `le_inf : a ≤ b → a ≤ c → a ≤ b ⊓ c`
-/

#check Lattice

/-
The operations `⊔` and `⊓` automatically satisfy several additional properties.
-/

#check sup_comm
#check inf_comm
#check sup_assoc
#check inf_assoc
#check sup_idem
#check inf_idem
#check sup_le_sup
#check inf_le_inf
#check inf_sup_self
#check sup_inf_self

/-
Distributivity however is not automatic, and is often false. Counterexamples
include subgroups and submodules (e.g., three distinct lines in `ℝ²`).

A distributive lattice is a lattice satisfying the additional axioms
* `sup_inf_left : a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)`
* `inf_sup_left : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`
-/

#check DistribLattice

/-
In fact, these two distributivity axioms are actually equivalent to each other!
-/

example (α : Type) [Lattice α] :
    (∀ a b c : α, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)) ↔
      ∀ a b c : α, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  sorry

/-
We can often generalize the `⊔` and `⊓` operations to arbitrary subsets.

A complete lattice is a lattice in which every subset has a least upper bound
and a greatest lower bound. In particular, applying this to `∅` or `Set.univ`
implies that that the lattice has a top element `⊤` and a bottom element `⊥`.
-/

#check CompleteLattice

/-
These new operations are denoted by `sSup` and `sInf`. There is also notation
`⨆` and `⨅` for indexed suprema and infima.
-/

example {α : Type*} [CompleteLattice α] (s : Set α) : α := sSup s
example {α : Type*} [CompleteLattice α] (s : Set α) : α := sInf s
example {α ι : Type*} [CompleteLattice α] (f : ι → α) : α := ⨆ i, f i
example {α ι : Type*} [CompleteLattice α] (f : ι → α) : α := ⨅ i, f i

/-
While lattices of subobjects such as `Subgroup G` are often complete, there are
unbounded lattices such as `ℝ` where only bounded sets have suprema and infima.
These are conditionally complete lattices. They use the same `sSup`, `sInf`,
`⨆`, and `⨅`, but lemmas names often use `csSup`, `csInf`, `ciSup`, and `ciInf`.
-/

#check ConditionallyCompleteLattice

#check Real.sSup_empty
#check Real.sInf_empty
#check Real.sSup_univ
#check Real.sInf_univ

/-
Manually proving an instance of `CompleteLattice` requires filling in 20 fields.
Luckily, there are tricks to produce instances of `CompleteLattice` more easily.
Here is a demonstration of the general method applied to subgroups of a group.
-/

variable {G : Type*} [Group G]

variable (G) in
structure MySubgroup where
  carrier : Set G
  one_mem : 1 ∈ carrier
  inv_mem {g} : g ∈ carrier → g⁻¹ ∈ carrier
  mul_mem {g h} : g ∈ carrier → h ∈ carrier → g * h ∈ carrier

namespace MySubgroup

theorem ext {H K : MySubgroup G} (h : H.carrier = K.carrier) : H = K := by
  cases H
  cases K
  congr

instance : SetLike (MySubgroup G) G where
  coe := carrier
  coe_injective _ _ := ext

inductive closureAux (S : Set G) : G → Prop
  | mem g : g ∈ S → closureAux S g
  | one : closureAux S 1
  | inv {g} : closureAux S g → closureAux S g⁻¹
  | mul {g h} : closureAux S g → closureAux S h → closureAux S (g * h)

def closure (S : Set G) : MySubgroup G where
  carrier := {g | closureAux S g}
  one_mem := closureAux.one
  inv_mem := closureAux.inv
  mul_mem := closureAux.mul

instance : PartialOrder (MySubgroup G) :=
  PartialOrder.ofSetLike (MySubgroup G) G

theorem closure_le_iff {S : Set G} {H : MySubgroup G} :
    closure S ≤ H ↔ S ⊆ H := by
  refine ⟨fun h g hg ↦ h (closureAux.mem g hg), fun h g hg ↦ ?_⟩
  induction hg with
  | mem g hg => exact h hg
  | one => exact H.one_mem
  | inv _ hg => exact H.inv_mem hg
  | mul _ _ hg hh => exact H.mul_mem hg hh

theorem gc : GaloisConnection closure ((↑) : MySubgroup G → Set G) :=
  fun _ _ ↦ closure_le_iff

def gi : GaloisInsertion closure ((↑) : MySubgroup G → Set G) :=
  gc.toGaloisInsertion fun _ ↦ closureAux.mem

instance : CompleteLattice (MySubgroup G) :=
  gi.liftCompleteLattice

end MySubgroup

/-
There are many interesting examples of order theory showing up in mathlib.
One more example is the proof of `IntermediateField.normal_iSup` which
requires knowing that an infinite supremum is the union of finite suprema.
This is deduced from the much more general order-theoretic theorem
`CompleteLattice.IsCompactElement.exists_finset_of_le_iSup`
-/

#check IntermediateField.normal_iSup
#check IntermediateField.exists_finset_of_mem_iSup
#check CompleteLattice.IsCompactElement.exists_finset_of_le_iSup
#check IsCompactElement
#check IsCompactlyGenerated
