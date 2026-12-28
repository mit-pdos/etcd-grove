/- Membership writer with the logger and ID formatting calls discharged. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UpdateRaftAttributes
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.go_uber_org.zap.Logger__Info
public import Proof.go_uber_org.zap.Logger__check
public import Proof.go_uber_org.zap.zapcore.CheckedEntry__Write
public import Proof.go_uber_org.zap.internal.pool.Pool__Put
public import Proof.go_uber_org.zap.String
public import Proof.go_uber_org.zap.Strings
public import Proof.go_uber_org.zap.Bool
public import Proof.strconv.FormatUint
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend

@[expose] public section

namespace Perennial.EtcdGrove.membership

open Iris Iris.BI Iris.ProofMode

section writer

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem RaftCluster.wp_UpdateRaftAttributes :
    RaftCluster.UpdateRaftAttributes.spec (GF := GF) (hG := hG) :=
  RaftCluster.UpdateRaftAttributes.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    (zap.Logger.Info.wp_proof zap.Logger.check.wp_proof
      (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof))
    zap.String.wp_proof zap.Strings.wp_proof zap.Bool.wp_proof

end writer

section backend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Instantiate the writer's save at the schema backend, retaining the URL loan.
The precondition contains the apply hook and the update of the members bucket. -/
theorem beSavePeerOk_of_schema
    (hSave : schema.membershipBackend.MustSaveMemberToBackend.specClosePeer (GF := GF) (hG := hG))
    (pu : GoSlice) (mb lg : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : GoString → Prop) (bk : GMap GoString backend.BktData)
    (mm : apply.MemberM) (W : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (hS : S go!"members") (hbm : (bk.lookup go!"members").isSome) (hm : d.P.has mvcc.membersBI)
    (hlg : lg ≠ null) (hf : f ≠ func.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ backend.plHookRO d.γB f ∗
      backend.isBackend d.γB d.P W P d.be Pr ⊢
    ∀ m : Loc, membership.beSavePeerOk
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mb⟩
      m pu mm
      iprop(Pre ∗ mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
        apply.bkWT d ∗ apply.bkRT d ∗ backend.rbPart d.γB S bk ∗
        backend.rbCloseS d.γB P Q Post Pr S bk (apply.bkPut bk go!"members"
          (apply.memberKey mm.id) (apply.memberEnc mm)))
      iprop(Post ∗ apply.bkRT d ∗ backend.rbOwnIn d.γB S
        (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm))) := by
  iintro ⟨#Hpkg, #Hbe, #Hlg, #Hhk, #HB⟩ %m
  iunfold membership.beSavePeerOk
  iintro !> %Φ !> ⟨⟨Hp, Hrun, Hw, Ht, Hb, Hu⟩, Hmm⟩ HΦ
  wp_apply (hSave pu mb lg d P f Pre Q Post S bk m mm W Pr hS hbm hm)
    $$ [Hp Hrun Hw Ht Hb Hu Hmm] as ⟨Hpost, Ht, Hb, Hmm⟩
  · iframe #; iframe
    isplitr; (ipureintro; exact hlg)
    ipureintro; exact hf
  iapply HΦ
  iframe

end backend

end Perennial.EtcdGrove.membership
