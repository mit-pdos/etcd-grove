/-
`metadata.MD.Copy` (grpc, `metadata/metadata.go`): a fresh map with `md`'s keys, each value a fresh
copy (`copyOf`) of `md`'s. Called, as Goose calls a value-receiver method on a variable, through a
`*MD` `l` holding the map `md`; `md` is `nil` (the copy is then an empty, non-nil map) or a map the
caller holds at any fraction, each of its values a slice of strings `V k` at any fraction. The server
stream's `writeHeaderLocked` and `WriteStatus` (the stats handler's `OutHeader`/`OutTrailer`) and its
`Header` call it (the grpc model's `model_transport.go`; #81 stage A11). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `l.Copy()` (`l` a `*MD`, at any fraction, holding `md`): a fresh map `out` with the keys of `m`
(`md`'s entries, none for a `nil` `md`), whose value at a key is a fresh slice holding the same
strings, `V k`, as `md`'s. -/
abbrev metadata.MD.Copy.spec : Prop :=
  ∀ (l : Loc) (dl : DFrac) (md : GoMap) (m : GMap GoString GoSlice) (dq : DFrac)
    (V : GoString → List GoString) (dv : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗ l ↦{dl} md ∗
      (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) ∗ [∗map] k ↦ sl ∈ m, sl ↦*{dv} V k }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.metadata.MD.ty @!! go!"Copy"))
      (Val #()))
  {{ (out : GoMap), RET #out; l ↦{dl} md ∗ (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) ∗
      ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ∗
      ∃ m' : GMap GoString GoSlice, out ↦$ m' ∗ ⌜∀ k, (m' !! k).isSome = (m !! k).isSome⌝ ∗
        [∗map] k ↦ sl ∈ m', sl ↦* V k }}

end spec

end EtcdGrove
end Perennial
