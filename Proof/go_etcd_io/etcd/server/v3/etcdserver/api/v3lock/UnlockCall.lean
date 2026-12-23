/- Unlock uses just the delete of this request's key with this context. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3lock

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

/-- The one delete the handler calls, carrying a postcondition on the decoded header. -/
def unlockDeleteAt (kv ctx : GoInterfaceOk) (key : GoString) (Q : HdrM → IProp GF) : IProp GF :=
  iprop(□ {{ levelTok 0 }}
    (App (App (App (Val #(methods kv.ty go!"Delete" kv.v)) (Val #(GoInterface.ok ctx)))
      (Val #key)) (Val #slice.nil))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (m : HdrM),
        structFieldRef go_etcd_io.etcd.client.v3.DeleteResponse go!"Header" resp ↦□ hdr ∗
        hdrFull hdr m ∗ Q m)) }})

instance unlockDeleteAt_persistent (kv ctx : GoInterfaceOk) (key : GoString) (Q : HdrM → IProp GF) :
    Persistent (unlockDeleteAt kv ctx key Q) := by
  unfold unlockDeleteAt
  infer_instance

/-- The handler forwards the same header and the success evidence of the call. -/
theorem lockServer.Unlock.wp_proofCall (ls c req : Loc) (ksl : GoSlice) (key : GoString)
    (kv ctx : GoInterfaceOk) (Q : HdrM → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock ∗
      levelTok 0 ∗ (isLockServer ls c ∗ clientKVAddr c ↦□ GoInterface.ok kv ∗
      structFieldRef v3lockpb.UnlockRequest go!"Key" req ↦□ ksl ∗ ksl ↦*□ key ∗
      unlockDeleteAt kv ctx key Q) }}
    (App (App (Val (ls @!! go.GoType.PointerType lockServer.ty @!! go!"Unlock"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3lockpb.UnlockResponse) (m : HdrM),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗ hdrFull hdr m ∗ Q m) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hls, #Hkv, #Hkf, #Hks, #HDel⟩
  iunfold isLockServer at Hls
  iunfold unlockDeleteAt at HDel
  wp_auto
  wp_apply wp_bytes_to_string ksl key DFrac.discard $$ [$Hks] as -
  (try wp_auto)
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty)]
  (try wp_auto)
  wp_apply HDel $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  icases Hres with (%Herr | ⟨%Herr, %hdr, %m, #Hhdr, #Hfull, HQ⟩)
  · cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      exact ⟨rfl, Herr⟩
  · subst Herr
    (try wp_auto)
    irename «$r0» => Hr
    generalize «$r0_ptr» = r at *
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists hdr, _, m
    iframe Hr Hfull HQ
    ipureintro
    rfl

end Perennial.EtcdGrove.v3lock
end
