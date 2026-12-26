/-
**The six registrations of QuePaxa's messages, before and after `EnableTracing`'s new rule** (#102, "A1", 2026-12-25; Lean-first, no Rocq
counterpart): a check for the reviewers of the axioms, used by no proof.

The axioms `pb{ProposerMessageT,DecideRequestT,DecisionsT}_reqReg` and `pb{RecorderResponseT,DecideResponseT,EmptyT}_repReg` (`PerTypeConsensus.lean`) are equations
between the registry of message models and a model. Each model's sender predicate holds `isPkgInit raxos.replica.src`, whose meaning changed in two places: grpc's package fact
has a `fixCell` where it had `EnableTracing ↦□ false`, and the package's own fact has `tracingOff`. So the models changed, though no text of theirs did. An equation about the new model
does not follow from the one about the old model. What holds, and is proved here:

* `srcInit_old`: the new `isPkgInit raxos.replica.src` entails the old one (`srcInitOld`, with the old texts of the two facts; no other fact of the closure changed);
* `pmSend_old`, ..., `emptySend_old`: each of the six new sender predicates entails the old one. The models have no other field with the package fact;
* `registries_joint_witness`: one reading of the two registries, `grpcReqModelOf.interp` and `grpcRepModelOf.interp`, has all six new models as its values at once, so the six
  axioms agree with each other.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src go_etcd_io.etcd.cache.v3

section old
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The old texts -/

/-- grpc's package fact (`grpcInit`), its old text: `EnableTracing` read-only. -/
def grpcInitOld : IProp GF :=
  iprop(globalAddr google_golang_org.grpc.EnableTracing ↦□ false ∗
    globalAddr google_golang_org.grpc.metadataFromOutgoingContextRaw ↦□
      (functions google_golang_org.grpc.metadata.fromOutgoingContextRaw [] : GoFunc) ∗
    globalAddr google_golang_org.grpc.globalServerOptions ↦□ (zero_val GoSlice) ∗
    globalAddr google_golang_org.grpc.globalDialOptions ↦□ (zero_val GoSlice) ∗
    globalAddr google_golang_org.grpc.globalPerTargetDialOptions ↦□ (zero_val GoSlice) ∗
    (∃ M : GMap GoString GoInterface, google_golang_org.grpc.resolver.resolverRegistry M ∗
      ⌜google_golang_org.grpc.resolver.regFrozen M⌝) ∗
    (∃ c : Loc, globalAddr google_golang_org.grpc.logger ↦□
      interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty) #c) ∗
    (∃ e1 e2 e3 e4 : Loc,
      globalAddr google_golang_org.grpc.errNoTransportSecurity ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e1 ∗
      globalAddr google_golang_org.grpc.errTransportCredsAndBundle ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e2 ∗
      globalAddr google_golang_org.grpc.errNoTransportCredsInBundle ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e3 ∗
      globalAddr google_golang_org.grpc.errTransportCredentialsMissing ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e4) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.transportFailureCodes ↦□ sl ∗
      sl ↦*□ grpcTransportFailureCodes) ∗
    globalAddr google_golang_org.grpc.errTransportClosing ↦□
      google_golang_org.grpc.connectionError.mk go!"transport is closing" ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errStreamDone ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"the stream is done" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errHeaderListTooLarge ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"connection error: COMPRESSION_ERROR" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errMalformedFrame ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"grpc: malformed frame" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.http2ErrConvTab ↦□ sl ∗
      sl ↦*□ grpcHttp2ErrConvTab) ∗
    globalAddr google_golang_org.grpc.grpcStatusDetailsBinHeader ↦□ (go!"grpc-status-details-bin" : GoString) ∗
    (∃ e : GoInterface, globalAddr google_golang_org.grpc.errIllegalHeaderWrite ↦□ e ∗
      ⌜e ≠ GoInterface.nil ∧ hasGRPCStatus e ∧ ∀ ii, e = GoInterface.ok ii →
        ii.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ∧ ∃ l : Loc, ii.v = #l⌝) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.http2ErrCodeNames ↦□ sl ∗
      sl ↦*□ grpcHttp2ErrCodeNames) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errConnClosing ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      x.[_root_.Perennial.errors.errorString, go!"s"] ↦□ (go!"grpc: the connection is closing" : GoString)) ∗
    (∃ e : GoInterface, globalAddr google_golang_org.grpc.ErrClientConnClosing ↦□ e ∗
      ⌜e ≠ GoInterface.nil ∧ hasGRPCStatus e ∧ ∀ ii, e = GoInterface.ok ii →
        ii.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ∧ ∃ l : Loc, ii.v = #l⌝ ∗ statusErrOk e) ∗
    ∃ dso : google_golang_org.grpc.serverOptions,
      globalAddr google_golang_org.grpc.defaultServerOptions ↦□ dso ∗ ⌜grpcDefaultSrvOpts dso⌝)

/-- grpc's package fact with the old text. (Its type is written with `@`, and `srcPkgOld`'s too, so that `etc/gen-init.py`, which finds the packages' facts by their text, does not take
it for grpc's.) -/
@[reducible] def grpcPkgOld : @IsPkgInit (IProp GF) _ pkg_id.google_golang_org.grpc :=
  define_is_pkg_init grpcInitOld

section
attribute [local instance 100000] grpcPkgOld

/-- The package's fact with the old text: its own part `srcState`, and grpc's as `grpcPkgOld`. -/
@[reducible] def srcPkgOld : @IsPkgInit (IProp GF) _ pkg_id.raxos.replica.src :=
  define_is_pkg_init srcState
end

/-- `isPkgInit raxos.replica.src`, as it was. -/
def srcInitOld : IProp GF :=
  @isPkgInit (IProp GF) _ pkg_id.raxos.replica.src srcPkgOld

/-- `pmSend`'s old text. -/
def pmSendOld (l : Loc) (m : PM) : IProp GF :=
  iprop(⌜pmIn m⌝ ∗ srcInitOld ∗ repPM l .discard m)

/-- `dReqSend`'s old text. -/
def dReqSendOld (l : Loc) (ids : List GoString) : IProp GF :=
  iprop(srcInitOld ∗ repDReq l .discard ids)

/-- `decsSend`'s old text. -/
def decsSendOld (l : Loc) (ds : List DSlot) : IProp GF :=
  iprop(⌜∀ d ∈ ds, dslotIn d⌝ ∗ srcInitOld ∗
    repDecs l .discard ds)

/-- `rrSend`'s old text. -/
def rrSendOld (l : Loc) (r : RR) : IProp GF :=
  iprop(⌜rrIn r ∧ (encRR r).length < 2 ^ 32⌝ ∗ srcInitOld ∗ repRR l .discard r)

/-- `dRespSend`'s old text. -/
def dRespSendOld (l : Loc) (bs : List Batch) : IProp GF :=
  iprop(⌜(∀ b ∈ bs, batchIn b) ∧ (encDResp bs).length < 2 ^ 32⌝ ∗ srcInitOld ∗
    repDResp l .discard bs)

/-- `emptySend`'s old text. -/
def emptySendOld (l : Loc) : IProp GF :=
  iprop(srcInitOld ∗ repEmpty l .discard)

/-! ## The new ones entail them -/

/-- grpc's new package fact and `tracingOff` give the old package fact. -/
theorem grpcInit_old :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ tracingOff ⊢
      @isPkgInit (IProp GF) _ pkg_id.google_golang_org.grpc grpcPkgOld := by
  rw [isPkgInit_unfold, @isPkgInit_unfold (IProp GF) _ pkg_id.google_golang_org.grpc grpcPkgOld]
  unfold named
  iintro ⟨⟨#Hd, #Hi⟩, #Ht⟩
  isplitl []
  · iexact Hd
  imodintro
  ihave Hi' : (go_etcd_io.etcd.cache.v3.grpcInit : IProp GF) $$ []
  · iexact Hi
  icases Hi' with ⟨-, Hr⟩
  ihave Ho : (grpcInitOld : IProp GF) $$ [Hr]
  · unfold grpcInitOld
    isplitl []
    · iunfold tracingOff at Ht; iexact Ht
    iexact Hr
  iexact Ho

/-- **The new `isPkgInit raxos.replica.src` entails the old one.** -/
theorem srcInit_old :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ⊢ srcInitOld := by
  unfold srcInitOld
  iintro #H
  ihave #Ht := raxos.replica.src.tracingOff_of_init $$ H
  ihave #Hg : @isPkgInit (IProp GF) _ pkg_id.google_golang_org.grpc grpcPkgOld $$ []
  · iapply grpcInit_old
    iframe Ht
    iPkgInit
  ihave Hs : iprop(srcState ∗ tracingOff : IProp GF) $$ []
  · iapply isPkgInit_access $$ H
  icases Hs with ⟨#Hs, -⟩
  rw [@isPkgInit_unfold (IProp GF) _ pkg_id.raxos.replica.src srcPkgOld]
  unfold named
  isplitl []
  · imodintro
    delta srcPkgOld
    dsimp only
    repeat (isplitl []; · first | iexact Hg | iPkgInit)
    itrivial
  · imodintro
    iexact Hs

theorem pmSend_old (l : Loc) (m : PM) : pmSend (GF := GF) l m ⊢ pmSendOld l m := by
  unfold pmSend pmSendOld
  iintro H
  icases H with ⟨%h, #Hp, H⟩
  isplitr
  · ipureintro; exact h
  iframe H
  iapply srcInit_old $$ Hp

theorem dReqSend_old (l : Loc) (ids : List GoString) : dReqSend (GF := GF) l ids ⊢ dReqSendOld l ids := by
  unfold dReqSend dReqSendOld
  iintro H
  icases H with ⟨#Hp, H⟩
  iframe H
  iapply srcInit_old $$ Hp

theorem decsSend_old (l : Loc) (ds : List DSlot) : decsSend (GF := GF) l ds ⊢ decsSendOld l ds := by
  unfold decsSend decsSendOld
  iintro H
  icases H with ⟨%h, #Hp, H⟩
  isplitr
  · ipureintro; exact h
  iframe H
  iapply srcInit_old $$ Hp

theorem rrSend_old (l : Loc) (r : RR) : rrSend (GF := GF) l r ⊢ rrSendOld l r := by
  unfold rrSend rrSendOld
  iintro H
  icases H with ⟨%h, #Hp, H⟩
  isplitr
  · ipureintro; exact h
  iframe H
  iapply srcInit_old $$ Hp

theorem dRespSend_old (l : Loc) (bs : List Batch) : dRespSend (GF := GF) l bs ⊢ dRespSendOld l bs := by
  unfold dRespSend dRespSendOld
  iintro H
  icases H with ⟨%h, #Hp, H⟩
  isplitr
  · ipureintro; exact h
  iframe H
  iapply srcInit_old $$ Hp

theorem emptySend_old (l : Loc) : emptySend (GF := GF) l ⊢ emptySendOld l := by
  unfold emptySend emptySendOld
  iintro H
  icases H with ⟨#Hp, H⟩
  iframe H
  iapply srcInit_old $$ Hp

/-! ## The registry's values -/

/-- **One reading of the two registries that has all six models, as they are now, at once.** The two tables are the ones of convention G-6 (`PerTypeConsensus.lean`),
each a function defined on every Go type. So the six axioms hold together. -/
theorem registries_joint_witness :
    grpcReqModelOf.interp GF ProposerMessage.ty = some (pbProposerMessageT (GF := GF)) ∧
    grpcReqModelOf.interp GF DecideRequest.ty = some (pbDecideRequestT (GF := GF)) ∧
    grpcReqModelOf.interp GF Decisions.ty = some (pbDecisionsT (GF := GF)) ∧
    grpcRepModelOf.interp GF RecorderResponse.ty = some (pbRecorderResponseT (GF := GF)) ∧
    grpcRepModelOf.interp GF DecideResponse.ty = some (pbDecideResponseT (GF := GF)) ∧
    grpcRepModelOf.interp GF raxos.replica.src.Empty.ty = some (pbEmptyT (GF := GF)) :=
  ⟨pbProposerMessageT_reqReg_witness, pbDecideRequestT_reqReg_witness, pbDecisionsT_reqReg_witness, pbRecorderResponseT_repReg_witness, pbDecideResponseT_repReg_witness, pbEmptyT_repReg_witness⟩

end old

#print axioms srcInit_old
#print axioms pmSend_old
#print axioms dReqSend_old
#print axioms decsSend_old
#print axioms rrSend_old
#print axioms dRespSend_old
#print axioms emptySend_old
#print axioms registries_joint_witness

end Perennial.raxos.msg
