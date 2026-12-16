/-
The trust boundary: `(*raftpb.ConfState).String()` (names-only: protobuf-go's reflective text format, which no
project here translates or models). An axiom by coordinator-E's ruling (#92, 2026-12-11, M1's csStr), the spec
unchanged. Retirement plan: pbgen's text-format model (`models/README.md`, "The protobuf model": a generated
`PbModelText` per message), which would also retire `RangeRequest.String.wp_proof`.

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `raftpb.ConfState.String.implOk`, of that body, with the model witness
`raftpb.ConfState.String.implOk_witness`, and `raftpb.ConfState.String.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `raftpb.ConfState.String.spec` (`Spec/go_etcd_io/raft/v3/raftpb/ConfState__String.lean`) of a body `impl` in place of the table entry. -/
abbrev raftpb.ConfState.String.implSpec (impl : val) : Prop :=
  ∀ (p : Loc) (dq : DFrac) (o : Option CSC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ csOptCC p dq o }}
    (App (App (Val impl) (Val #p)) (Val #()))
  {{ (s : GoString), RET #s; csOptCC p dq o }}

include sem in
/-- **Trust boundary** (M1 csStr, 2026-12-11; E #92). Why it is true (raft `b867cf13` + fork, protobuf-go v1.36.12,
measured under go1.27.3: `/shared/tmp/zeldovich-proving-3/m1/goev/t/pb/`):
- `ConfState.String` is `protoimpl.X.MessageStringOf(x)` (`raftpb/raft.pb.go`), that is
  `prototext.MarshalOptions{}.Format(m)` (`internal/impl/api_export.go:175-177`).
- A nil `*ConfState` (`o = none`): `ProtoReflect()` is not `IsValid`, and `Format` returns `"<nil>"`, no panic.
- Otherwise `Format` (`encoding/prototext/encode.go:92-101`) marshals with `AllowPartial`, `EmitUnknown`, invalid
  UTF-8 allowed, and ignores `Marshal`'s error. It reads only `Voters`, `Learners`, `VotersOutgoing`, `LearnersNext`,
  `AutoLeave` and the unknown fields. Its one store, `ProtoReflect`'s atomic `StoreMessageInfo`, is in the message's
  state cell, which `pbMsg` keeps inside its invariant (unmodelled, as in every protobuf precedent).
- Its one panic is `marshalUnknown`'s (`encode.go:305-342`) on malformed unknown bytes: a truncated tag or value
  (`b[n:]` with `n < 0`), or wire type 4, 6 or 7 (measured). `csOptCC`'s `pbMsg` carries `ufWire csSchema uf`
  (`InvPbCore.lean`, `UfWire.lean`): bytes protobuf-go's decoder accepted with the same `protowire.Consume*`, so
  tag numbers 1..2^31-1, wire types 0, 1, 2, 3, 5 and groups closed. `marshalUnknown` re-parses them without error.
- `detrand`'s seed is computed at package init, not by this call.
The spec says nothing of the string and gives the resource back. False over a `csOptCC` without `pbMsg`'s `ufWire`
(the unknown-field panics).

(etcd-grove#94 N8, 2026-12-15) Stated of the `opaque` body `go_etcd_io.raft.v3.raftpb.ConfState.String.impl` (`TrustedCode/`, goose
`trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`raftpb.ConfState.String.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom raftpb.ConfState.String.implOk [_root_.Perennial.go_etcd_io.raft.v3.raftpb.Assumptions] : raftpb.ConfState.String.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.raft.v3.raftpb.ConfState.String.impl

/-- **A model of `go_etcd_io.raft.v3.raftpb.ConfState.String.impl`**: the body that returns the empty string, the message untouched has `raftpb.ConfState.String.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `raftpb.ConfState.String.implOk` into this theorem. -/
theorem raftpb.ConfState.String.implOk_witness :
    raftpb.ConfState.String.implSpec (GF := GF) (hG := hG)
      (λ: "p", λ: <>, #(go!"") : val) := by
  intro p dq o
  wp_start as Hcs
  iapply HΦ
  iexact Hcs

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- `raftpb.ConfState.String.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem raftpb.ConfState.String.wp_proof : raftpb.ConfState.String.spec (GF := GF) (hG := hG) := by
  intro p dq o
  wp_start as Hpre
  wp_apply (raftpb.ConfState.String.implOk p dq o) $$ [$Hpkg $Hpre]
  iexact HΦ

end link

end EtcdGrove
end Perennial
