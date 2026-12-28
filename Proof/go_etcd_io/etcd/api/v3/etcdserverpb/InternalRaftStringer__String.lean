/-
The trust boundary: `etcdserverpb.InternalRaftStringer.String()` (`raft_internal_stringer.go:30-77`), which
formats the request through protobuf's `String()` (prototext, by reflection). goose `trusted`: an `opaque` body
(`TrustedCode/go_etcd_io/etcd/api/v3/etcdserverpb.lean`), the axiom `InternalRaftStringer.String.implOk` with the
model witness `InternalRaftStringer.String.implOk_witness`. (2026-12-28: until then the axioms
`txn.WarnOfExpensiveRequest.implOk` and `txn.WarnOfFailedRequest.implOk` over its two callers, now proved.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `InternalRaftStringer.String.spec` of a body `impl` in place of the method. -/
abbrev InternalRaftStringer.String.implSpec (impl : val) : Prop :=
  ∀ (sp p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      sp ↦□ etcdserverpb.InternalRaftStringer.mk p ∗ ⌜p ≠ null⌝ ∗
      ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (App (Val impl) (Val #sp)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- (TRUSTED) **`InternalRaftStringer.String()`** (2026-12-28): the claim made about the `opaque` body
`etcdserverpb.InternalRaftStringer.String.impl` (`TrustedCode/`, goose `trusted`), to which the package's
`Assumptions` pin the method of `*InternalRaftStringer`. Go (`raft_internal_stringer.go:30-77`): it reads
`as.Request` and its fields and formats them by protobuf's `String()` and the redacting stringers. It writes
nothing but the messages' cached message info (atomically, outside every field owned here).

**The two ways the formatting panics, and what excludes each, at every level it walks** (checked against the
message's 32 sub-message fields, 2026-12-28, and by `etc/irr-levels-check.py` against the descriptors; the same two that made `v3rpc.logUnaryRequestStats`'s old spec false):

1. *Unknown fields that are not wire records* (`prototext.marshalUnknown`). `irrUfIs` gives one content `c` with
   `EtcdPb.irrUfRo p c` (each level's `unknownFields` cell read-only at `c`'s bytes) and `EtcdPb.irrUfValid c`
   (each level's bytes are `ufWire`; `EtcdPb.irrLevels_valid`: `lvOk (irrLevels c)`). Both have a conjunct for:
   - the request itself, and each of its 32 sub-messages (the header and the presence-only ones included);
   - a transaction (`txnReqUfRo`, `txnReqLevels`): each comparison, each `RequestOp` of both branches
     (`reqOpUfRo`), its put, range, delete, and its nested transaction, recursively;
   - a lease checkpoint request's checkpoints (`leaseCheckpointReqUfRo`), a user addition's `Options`
     (`authUserAddReqUfRo`), a grant's `Perm` (`grantPermReqUfRo`), a member's attributes (`memberAttrSetReqUfRo`).
   No other message field has message fields. The redacting copies (`loggablePutRequest`,
   `loggableValueCompare`) have no unknown fields.
2. *A nil pointer the stringers dereference.* `internalRaftRequestIs` (of `internalRaftRequestFullIs`) has, literally:
   - `Txn`: `txn.txnRequestIsW`, `⌜rt ≠ null⌝`; at every nesting, `requestOpIsW` has `⌜p ≠ null⌝` of each
     `RequestOp`, a non-nil wrapper (its field is owned) and a non-nil request in it; `compareIs` has `⌜c ≠ null⌝` of
     each comparison and `⌜w ≠ null⌝` of its `TargetUnion`'s wrapper (`len(cv.Value)`);
   - `LeaseCheckpoint`: `checkpointIs` of each checkpoint; `ClusterMemberAttrSet`: `memberAttrSetIs`'s `⌜a ≠ null⌝`.
   `InternalRaftRequest`'s own fields are tested by the switch, or are `nil` for prototext, which skips them; a nil
   `Header` formats as `<nil>`. `sp`'s cell and `⌜p ≠ null⌝` cover `as` and `as.Request`.

(Third, a stack overflow on an unbounded nesting: `irrUfIs`'s `irrWTxn.marshals`.) -/
axiom InternalRaftStringer.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    InternalRaftStringer.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.String.impl

/-- **A model of `etcdserverpb.InternalRaftStringer.String.impl`**: the body that returns the empty string has
`InternalRaftStringer.String.implSpec` in every semantics instance, so interpreting the `opaque` as it turns
`InternalRaftStringer.String.implOk` into this theorem. -/
theorem InternalRaftStringer.String.implOk_witness :
    InternalRaftStringer.String.implSpec (GF := GF) (hG := hG)
      (λ: "sp", λ: <>, #(go!"") : val) := by
  intro sp p
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `InternalRaftStringer.String.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem InternalRaftStringer.String.wp_proof : InternalRaftStringer.String.spec (GF := GF) (hG := hG) := by
  intro sp p
  wp_start as Hpre
  wp_apply (InternalRaftStringer.String.implOk sp p) $$ [$Hpkg $Hpre]
  iexact HΦ

end link

end EtcdGrove
end Perennial
