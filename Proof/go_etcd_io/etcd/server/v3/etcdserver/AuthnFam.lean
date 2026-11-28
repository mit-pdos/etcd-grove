/-
(etcd#21401, pr-nocrash follow-up 4) **A round of `Authenticate`'s retry loop**, whatever the
context's request id: `0` (no interceptor's id: each round draws an id from the generator, the
normal proposal, `authnRaft_on`), or the interceptor's (the rounds a family, `raftRequest.specFam`).
The round's token `authnRoundTok` is the loop's invariant's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthnOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequestFam

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The round's token of `Authenticate`'s loop for the user `name`** (exclusive): the context's
request id `x`, and, if not `0`, the family's round token. -/
def authnRoundTok (ρ : ReqNames) (ctx : GoInterfaceOk) (name : GoString) : IProp GF :=
  iprop(∃ x : w64, context.reqIdIs ctx x ∗
    (⌜x = W64 0⌝ ∨ (⌜x ≠ W64 0⌝ ∗ ∃ o : Option (List w8 × GName × GoString),
      famTok ρ x o ∗ ⌜famOk name x o⌝)))

/-- The request id's token gives the loop's first round's. -/
theorem authnRoundTok_of (ρ : ReqNames) (ctx : GoInterfaceOk) (name : GoString) :
    reqIdTok (GF := GF) ρ ctx ⊢ authnRoundTok ρ ctx name := by
  iintro H
  iunfold reqIdTok at H
  icases H with ⟨%x, #Hx, Ht⟩
  iunfold authnRoundTok
  iexists x
  iframe Hx
  by_cases h : x = W64 0
  · ileft; ipureintro; exact h
  · iright
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    isplitr
    · ipureintro; exact h
    iexists none
    rw [famTok_none]
    iframe Ht
    ipureintro; trivial

/-- **One round of `Authenticate`'s proposal** (auth on; `authnRaft_on`'s, at any request id of the
context): the round's token back with the answer. -/
theorem authnRound (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hRRF : EtcdServer.raftRequest.specFam (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (p : Loc) (name pre : GoString)
    (hpre : auth.tokPrefixOk pre) (F : mvcc.Log) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM true s E ρ ∗ srvLeadTimeReader s ∗ srvLoggerOk s ∗ srvLgReader s ∗ E.RD ∗
        □ (|==> idCred ρ.ids 1) ∗ authnRoundTok ρ ctx name ∗
        context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗
        context.startTimeOk ctx ∗ irrNoHdrIs p (irrAuthenticate ⟨name, [], pre⟩) ∗
        (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
        srvApi.kvLogLb E.γs F }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest"))
        (Val #(GoInterface.ok ctx))) (Val #p))
    {{ (resp err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ srvLgReader s ∗ E.RD ∗
        applyErrIs err ∗
        ((⌜err = GoInterface.nil⌝ ∗ authnRoundTok ρ ctx name ∗
            ∃ (rp : Loc) (v : etcdserverpb.AuthenticateResponse),
            ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty) #rp⌝ ∗
            rp ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ∗ auth.tokIssued γa v.Token' name) ∨
         ⌜resp = GoInterface.nil ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, #Hsrv, Hlt, #HlgO, HLg, Hrd, #HNR, Hrt, #Hctx, #Hlib, #Hspc, #Hst, #Hirr, Hhdr, #HF⟩ HΦ
  iunfold authnRoundTok at Hrt
  icases Hrt with ⟨%x, #Hx, (%Hx0 | ⟨%Hx0, %o, Hft, %Hfo⟩)⟩
  · subst Hx0
    imod HNR with #Hc
    ihave Hid := reqIdTok_zero ρ ctx $$ [$Hx $Hc]
    wp_apply authnRaft_on hRR s E ρ γa hγa ctx cd p name pre hpre F $$ [Hlt HLg Hrd Hid Hhdr]
      as %resp %err ⟨Hlt, HLg, Hrd, #HrE, Hout⟩
    · iframe #; iframe Hlt HLg Hrd Hid Hhdr
    iapply HΦ
    iframe Hlt HLg Hrd HrE
    icases Hout with (⟨%He, Hout⟩ | %Hne)
    · ileft
      iframe Hout
      isplitr
      · ipureintro; exact He
      iunfold authnRoundTok
      iexists W64 0
      iframe Hx
      ileft; ipureintro; rfl
    · iright; ipureintro; exact Hne
  · wp_apply hRRF s E ρ γa ctx cd p name pre x o F hγa Hx0 hpre Hfo $$ [Hlt HLg Hrd Hft Hhdr]
      as %resp %err ⟨Hlt, HLg, Hrd, #HrE, Hout⟩
    · iframe #; iframe Hlt HLg Hrd Hft Hhdr
    iapply HΦ
    iframe Hlt HLg Hrd HrE
    icases Hout with (⟨%He, ⟨%d0, %γf, %pre0, Hft, %Hfo'⟩, Hout⟩ | %Hne)
    · ileft
      iframe Hout
      isplitr
      · ipureintro; exact He
      iunfold authnRoundTok
      iexists x
      iframe Hx
      iright
      isplitr
      · ipureintro; exact Hx0
      iexists some (d0, γf, pre0)
      iframe Hft
      ipureintro; exact Hfo'
    · iright; ipureintro; exact Hne

end lemmas

end EtcdGrove
end Perennial
