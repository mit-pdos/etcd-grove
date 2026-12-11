/-
Lean-first (no Rocq counterpart).

# `leasetiming`'s register model (`Model()`, `step`), in pure terms

The model porcupine checks the lease-timing history against (`examples/etcd/dist/leasetiming`'s
`Model`): a register per key (`Reg`: its value `cur` and the values `pend` of the writes of unknown
outcome not yet seen), every key starting as `""` with nothing pending. `regStep` is Go's `step` on
one key's register: a read of unknown outcome constrains nothing; a read of `cur` changes nothing; a
read of a pending value takes that write's effect (the first such value leaves `pend`, `without`); any
other read is refused; a write of unknown outcome becomes pending; a write that applied (`EvApplied`)
sets `cur`; every other operation does nothing. `ltStep` steps the operation's key's register.

`ltM` is the model over porcupine's operations (boxed `Input`, `Output` values, `ltDec`), and it is
keyed by the input's key (`ltM_keyed`): so a linearizable history's restriction to a key is
linearizable (`Theory.linearizable_restrict`), which is what makes Go's `partition` by key sound for
the verdict `Illegal`.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
public import Proof.github_com.anishathalye.porcupine.Defs
public import Proof.github_com.anishathalye.porcupine.Restrict

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section pure
variable [GooseExts]

/-- A key's register (Go's `reg` without its key). -/
structure Reg where
  cur : GoString
  pend : List GoString
  deriving DecidableEq

/-- A key's register at the start (Go's `lookup` of a missing key). -/
def Reg.init : Reg := { cur := [], pend := [] }

/-- Go's `without(xs, v)`: `xs` without its first `v`, and whether `v` was in it. -/
def withoutL (v : GoString) : List GoString → List GoString × Bool
  | [] => ([], false)
  | x :: xs => if x = v then (xs, true) else
      let r := withoutL v xs
      (x :: r.1, r.2)

/-- **Go's `step` on one key's register** (see the file header; the kinds `KGet` 0, `KPut` 1, the
event `EvApplied` 4). -/
def regStep (r : Reg) (x : Input) (y : Output) : Option Reg :=
  if x.Kind' = W64 0 then
    if y.Unknown' = true ∨ y.Val' = r.cur then some r
    else
      let w := withoutL y.Val' r.pend
      if w.2 = true then some { cur := y.Val', pend := w.1 } else none
  else if x.Kind' = W64 1 then
    if y.Unknown' = true then some { r with pend := r.pend ++ [x.Val'] }
    else if y.Ev' = W64 4 then some { r with cur := x.Val' }
    else some r
  else some r

/-- The registers' state: every key's register. -/
abbrev LtSt := GoString → Reg

/-- `s` with key `k`'s register replaced by `r`. -/
def setR (s : LtSt) (k : GoString) (r : Reg) : LtSt := fun k' => if k' = k then r else s k'

/-- The initial state: every register at its start. -/
def ltInit : LtSt := fun _ => Reg.init

/-- **The model's step**: the input's key's register steps, the others stay. -/
def ltStep (s : LtSt) (x : Input) (y : Output) : Option LtSt :=
  (regStep (s x.Key') x y).map (fun r => setR s x.Key' r)

end pure

section boxed
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- The input `x`, boxed (`any(x)`). -/
abbrev boxIn (x : Input) : GoInterface := interface.mkOk Input.ty #x

/-- The output `y`, boxed (`any(y)`). -/
abbrev boxOut (y : Output) : GoInterface := interface.mkOk Output.ty #y

open Classical in
/-- **porcupine's operation as an input and an output**, if it is a boxed `Input` and `Output`. -/
def ltDec (io : OpV) : Option (Input × Output) :=
  if h : ∃ p : Input × Output, io = (boxIn p.1, boxOut p.2) then some h.choose else none

/-- **The model**, over porcupine's operations. -/
def ltM : SeqModel LtSt OpV where
  init := ltInit
  step s io := (ltDec io).bind fun p => ltStep s p.1 p.2

/-- An operation's key: its input's. -/
def ltKey (io : OpV) : Option GoString := (ltDec io).map fun p => p.1.Key'

/-- **The model is keyed by the input's key.** -/
theorem ltM_keyed : Keyed ltM ltKey (fun s k => s k) where
  nokey s a h := by
    simp only [ltKey, Option.map_eq_none_iff] at h
    simp [ltM, h]
  other s s' a k k' hs hk hne := by
    simp only [ltKey, Option.map_eq_some_iff] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    simp only [ltM, hp, Option.bind_some, ltStep, Option.map_eq_some_iff] at hs
    obtain ⟨r, -, rfl⟩ := hs
    simp [setR, hne]
  same s t a k hk hst s' hs := by
    simp only [ltKey, Option.map_eq_some_iff] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    simp only [ltM, hp, Option.bind_some, ltStep, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨r, hr, rfl⟩ := hs
    refine ⟨setR t p.1.Key' r, ⟨r, by rw [← hst]; exact hr, rfl⟩, ?_⟩
    simp [setR]

/-- **A linearizable history's restriction to a key is linearizable** against the model. -/
theorem ltM_restrict (k : GoString) {h : List (Op OpV)} (hl : Linearizable ltM h) :
    Linearizable ltM (restrict ltKey k h) :=
  linearizable_restrict ltM_keyed k hl

end boxed

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
end Perennial
