/-
Lean-first (no Rocq counterpart).

# etcdapi: the wire's buffers (2026-12-06, W2 of `notes/bbolt-etcdapi-proof.md`, §F "W2, the wire")

What the specs of `wire.go`'s `enc` and `dec` methods (and `dec.ops`, `server.go`) are stated over:

- `encOwn e bs`: the `enc` at `e` (a message being written) holds the bytes `bs`, its buffer `e.b`
  owned with its spare capacity (so that `append` may write in place);
- `decOwn d dq bs ok`: the `dec` at `d` (a message being read) has the bytes `bs` left to read, its
  buffer `d.b` at the fraction `dq` (the methods only read it), and the flag `ok` (false once a read
  went past the end).

The bytes are pure lists; what they mean is `WireDefs.lean`'s encoders. These are the package's own
buffers, unfolded by its own proofs (a caller that sends `e.b` takes the slice out of `encOwn`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI

section types
variable [GooseExts]

/-- Go's `etcdapi.enc`. -/
abbrev EEnc := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc
/-- Go's `etcdapi.dec`. -/
abbrev EDec := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec

end types

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- **A message being written**: the `enc` at `e` holds the bytes `bs` (its buffer owned, with its
spare capacity). -/
def encOwn (e : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ sl : GoSlice, e ↦ github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc.mk sl ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1))

/-- **A message being read**: the `dec` at `d` has the bytes `bs` left (its buffer at `dq`), with
the flag `ok`. -/
def decOwn (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool) : IProp GF :=
  iprop(∃ sl : GoSlice, d ↦ github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.mk sl ok ∗ sl ↦*{dq} bs)

end defs

end bbolt_etcdapi
end EtcdGrove
end Perennial
