/-
The uber-applier's request stringer (`&pb.InternalRaftStringer{Request: r}`) as a `fmt.Stringer` whose
`String()` returns (`txn.stringerOk`), from `etcdserverpb.InternalRaftStringer.String`'s boundary spec:
what `txn.WarnOfExpensiveRequest` and `txn.WarnOfFailedRequest` hand on (smallax, 2026-12-10, #92).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The stringer of a request the boundary spec covers, its `*sp` persisted: `stringerOk`. -/
theorem txn.stringerOk_irs
    (hIRS : etcdserverpb.InternalRaftStringer.String.spec (GF := GF) (hG := hG))
    (sp p : Loc) (rq : apply.IRRModel) (hp : p ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      typedPointsto sp (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) DFrac.discard ∗
      apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq ⊢
    txn.stringerOk (GF := GF) (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty) #sp) := by
  iintro ⟨#Hpb, #Hsp, #Hfull, #Huf⟩
  iunfold txn.stringerOk
  iexists _
  isplitr; · ipureintro; rfl
  iintro !> %Φ' !> - HΦ'
  wp_apply (hIRS sp p DFrac.discard rq) $$ [] as %str -
  · iframe #; ipureintro; exact hp
  iapply HΦ'
  itrivial

end lemmas

end EtcdGrove
end Perennial
