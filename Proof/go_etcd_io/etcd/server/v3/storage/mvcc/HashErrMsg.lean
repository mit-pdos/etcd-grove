/-
**A `HashByRev` error's message is short** (#99, helper "http", 2026-12-19): `mvcc.hashErrOk_error` with the
message bounded. A non-`nil` `hashErrOk` error is `ErrCompacted`'s or `ErrFutureRev`'s value, whose `Error()`
returns its fixed `errors.New` message (`"mvcc: required revision has been compacted"`, `"mvcc: required revision
is a future revision"`), fewer than 1000 bytes. The peer handler `/members/hashkv` answers `http.Error(w,
err.Error(), 400)`, and the raft member's protocol bounds every answer there (`raftProto`, `hkvProtoOkC`).
Untrusted: a proved law. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ErrLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- See the file header. -/
theorem mvcc.hashErrOk_errorShort (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      mvcc.hashErrOk err -∗ ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗
        □ ∀ Φ : val → IProp GF, ▷ (∀ m : GoString, ⌜m.length < 1000⌝ -∗ Φ #m) -∗
          WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }} := by
  iintro #Hp #He
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HnvC, #HnvF, -⟩
  iunfold EtcdGrove.errorsNewVar at HnvC HnvF
  icases HnvC with ⟨%xc, #Hxc, #HEc⟩
  icases HnvF with ⟨%xf, #Hxf, #HEf⟩
  iunfold mvcc.hashErrOk at He
  icases He with (%Hn | #He | #He)
  · exact absurd Hn hne
  · icombine He Hxc gives %Heq
    subst Heq
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xc⟩
    isplitr
    · ipureintro; rfl
    iintro !> %Φ HΦ
    iapply HEc
    inext
    iapply HΦ
    ipureintro; decide
  · icombine He Hxf gives %Heq
    subst Heq
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xf⟩
    isplitr
    · ipureintro; rfl
    iintro !> %Φ HΦ
    iapply HEf
    inext
    iapply HΦ
    ipureintro; decide

end laws

end EtcdGrove
end Perennial
