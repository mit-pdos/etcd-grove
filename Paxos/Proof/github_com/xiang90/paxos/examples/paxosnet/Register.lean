/-
# paxos on `examples/lib/remote` (notes/paxos-plain-plan.md; until 2026-12-01 the kit's `Kit.lean`,
notes/dsv-paxos.md): the register

* **The register** `woB`: linkv's pending-writes store (`linkv.PendSpec`) of the write-once register,
  on bounded strings (`BStr`: an input is a proposal's value, `Propose`'s premise
  `len < 2^48`): a proposal of `i` at state `σ` decides `σ.getD i` and answers it. Every proposal is
  a write (one of unknown outcome is pending: it may take effect later, once, or never).
* **The far side's store** `woR Γ` (`remote.RBase`): the register's state is the paxos invariant's
  other half (`own_state Γ`), the mask of the update is `paxosEop` (the paxos invariant and the
  clients' slots), the Go values and bytes are `Codec()`'s. Its linearization point is the paxos
  client's update: `lin_opAU`.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Base
public import Paxos.Proof.github_com.xiang90.paxos.Deploy
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

variable [Perennial.github_com.xiang90.paxos.PaxosNs]

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## The register -/

/-- A bounded string: the register's inputs and outputs. -/
abbrev BStr := {s : GoString // (s.length : Int) < 2 ^ 48}

/-- `w` as a bounded string, or `i` if it is not one. -/
instance BStr.countable : Pos.Countable BStr :=
  .ofInjective (fun x : BStr => Pos.Countable.encode x.1)
    (fun a b h => Subtype.ext (Pos.encode_inj h))

/-- `BStr`'s `BEq` is its decidable equality's (the instance linkv's pending lists erase with). -/
@[reducible] instance (priority := high) BStr.beq : BEq BStr := instBEqOfDecidableEq

@[irreducible] def bnd (w : GoString) (i : BStr) : BStr := if h : (w.length : Int) < 2 ^ 48 then ⟨w, h⟩ else i

theorem bnd_of {w : GoString} (h : (w.length : Int) < 2 ^ 48) (i : BStr) : bnd w i = ⟨w, h⟩ := by
  unfold bnd; rw [dif_pos h]

/-- The write-once register with failed proposals (linkv's pending-writes store). -/
def woB : linkv.PendSpec (Option GoString) BStr BStr where
  init := none
  step i σ := (some (σ.getD i.1), bnd (σ.getD i.1) i)
  isWrite _ := true

theorem woStep_eq (v : GoString) (σ : Option GoString) :
    woStep v σ = (some (σ.getD v), σ.getD v) := by
  cases σ <;> rfl

section vals
variable [GooseExts] [GoGlobalContext]

/-- An input, boxed (`any` holding a `string`). -/
abbrev strV (s : GoString) : GoInterface := interface.mkOk go.string #s

/-- An output, boxed (`any` holding an `Out`). -/
abbrev outV (u : Bool) (v : GoString) : GoInterface := interface.mkOk Out.ty #(Out.mk u v)

/-- `Codec()`'s bytes of an output `Out{u, v}`. -/
def encOutB (u : Bool) (v : GoString) : List w8 := (if u then W8 1 else W8 0) :: v

open Classical in
/-- `Codec()`'s bytes of a value: a bounded `Out`'s, or nothing for any other value (never
encoded). -/
def encOutV (v : GoInterface) : List w8 :=
  if h : ∃ p : Bool × BStr, v = outV p.1 p.2.1 then encOutB (choose h).1 (choose h).2.1 else []

end vals

/-! ## The far side's store -/

section base
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **The far side's store**: the paxos register (see the file header). -/
def woR.vals (Γ : Names) : RVals GF (Option GoString) BStr BStr BStr where
  B := woB
  sysState σ := own_state Γ σ
  Eop := paxosEop
  iv i := strV i.1
  ov o := outV false o.1
  unk _ := outV true []
  encIn i := i.1
  encOut := encOutV
  reads_stay i st h := by simp [woB] at h
  encIn_len i := by have := i.2; omega
  encOut_len v := by
    unfold encOutV
    split
    · rename_i h
      have := (Classical.choose h).2.2
      simp only [encOutB, List.length_cons]
      omega
    · simp

/-- The store, its values fixed (the `⌜x = iv i⌝` instance). -/
abbrev woR (Γ : Names) : RBase GF (Option GoString) BStr BStr BStr := (woR.vals Γ).toR

instance woR_timeless (Γ : Names) (σ : Option GoString) :
    Timeless ((woR (GF := GF) Γ).sysState σ) := by
  unfold woR woR.vals; simp only; infer_instance

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The register's linearization point is the paxos client's update** (for the caller's
postcondition read on the bounded output). -/
theorem lin_opAU [NetProtoGS] [RemoteGS] (Γ : Names) (i : BStr) (Φ : BStr → IProp GF) :
    lin (Gg := Gg) (woR Γ) i Φ ⊢ opAU Γ i.1 (fun w => Φ (bnd w i)) := by
  refine (lin_linFD (woR Γ) i Φ).trans ?_
  unfold linFD opAU
  simp only [woR, woR.vals, woB, woStep_eq]
  exact .rfl

end base

/-! ## porcupine's model -/

section model
variable [GooseExts] [GoGlobalContext]

/-- The configurations the model's `State{kn, val, pend}` stands for: without a known value,
nothing decided and `pend` all pending, or some `x` of `pend` decided and some of the others
pending; with `val` known, `val` decided and some of `pend` pending. -/
def woSet (kn : Bool) (val : GoString) (pend : List BStr) : linkv.PSet (Option GoString) BStr :=
  fun c => if kn then c.st = some val ∧ c.pend.Subperm pend
    else (c.st = none ∧ c.pend.Perm pend) ∨
      ∃ x ∈ pend, c.st = some x.1 ∧ c.pend.Subperm (pend.erase x)

open Classical in
/-- porcupine's operations as the register's: a boxed bounded `string` and a boxed bounded `Out`,
unknown (`err`) or not (`ok v`); anything else decodes to nothing. -/
def woDec (io : OpV) : Option (BStr × linkv.Ans BStr) :=
  if h : ∃ (i : BStr) (u : Bool) (w : BStr), io = (strV i.1, outV u w.1) then
    let i := choose h
    let u := choose (choose_spec h)
    let w := choose (choose_spec (choose_spec h))
    some (i, if u then .err else .ok w)
  else none

/-- **The register's porcupine model**, as the pending library's invariant sees it (its sequential
model only: `pendCtx` and `pendLib` name nothing else, and they are made at the start, before any
machine's heap): `pSeq woB` through `woDec`. -/
def woS0 {GF : BundledGFunctors} : ModelSpec GF (linkv.PSet (Option GoString) BStr) where
  M := linkv.pM woB woDec
  rep _ _ _ := iprop(True)
  ioOk i o := iprop(⌜(∃ x : BStr, i = strV x.1) ∧ ∃ (u : Bool) (w : BStr), o = outV u w.1⌝)
  ioOk_pers _ _ := by infer_instance

end model

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A model value: the boxed `State{kn, val, sl}` with `sl` read-only, holding `pend`'s strings;
its set is `woSet kn val pend`; `pend` has at most `k` entries (a step adds at most one). -/
def woRep (k : Nat) (v : GoInterface) (s : linkv.PSet (Option GoString) BStr) : IProp GF :=
  iprop(∃ (kn : Bool) (val : GoString) (sl : GoSlice) (pend : List BStr),
    ⌜v = interface.mkOk State.ty #(State.mk kn val sl) ∧ s = woSet kn val pend ∧
      pend.length ≤ k ∧ (val.length : Int) < 2 ^ 48⌝ ∗ sl ↦*□ pend.map Subtype.val)

/-- **The register's porcupine model** (pending proposals): `pSeq woB` through `woDec`. -/
def woS : ModelSpec GF (linkv.PSet (Option GoString) BStr) where
  M := (woS0 (GF := GF)).M
  rep k v s := woRep k v s
  ioOk := (woS0 (GF := GF)).ioOk
  ioOk_pers := (woS0 (GF := GF)).ioOk_pers

end spec

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
