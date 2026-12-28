/- Unlock with an actual KV client of a network of etcd members. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.UnlockCall
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMPut
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3lock

open Iris Iris.BI Iris.ProofMode Net client etcd_dist concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

/-- This one delete preserves the application's history predicate. -/
def unlockPreserves (γ : KMNames) (key : GoString) : Prop :=
  ∀ σ : KVState, γ.W σ.changes →
    γ.W (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key []))) σ).changes

theorem unlockPreserves_of_writable (γ : KMNames) [KMWritable γ] (key : GoString) :
    unlockPreserves γ key :=
  KMWritable.keep _

/-- Deletes introduce no puts to the protected keys. -/
theorem unlockPreserves_of_fence (γ : KMNames) (P : GoString → Prop)
    (hW : γ.W = onePutLog P) (key : GoString) : unlockPreserves γ key := by
  unfold unlockPreserves
  rw [hW]
  exact onePutLog_step P _ trivial

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

open mvcc txn in
/-- At the revision actually returned by Delete, the requested key is absent. This also
holds when no revision was created because the key was already absent. -/
theorem unlockHeader_of_km (γ : KMNames) (key : GoString) (σ : KVState) (r : w64)
    (hok : kvLogOk σ) (h63 : kvRevFits (σ.rev + 1))
    (hpost : kvLogOk (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key []))) σ))
    (hr : r = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key []))) σ).rev : Int)) :
    monoListLbOwn (GF := GF) γ.ch
      (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key []))) σ).changes ⊢
      etcdReached (EM := etcdModelOfKV γ) r ∗ etcdAbsent (EM := etcdModelOfKV γ) [] key r := by
  let o := deleteWireOf (opDeleteModel key [])
  let τ := kvOpStep (.deleteRange o) σ
  have hle : τ.rev ≤ σ.rev + 1 := by
    simp only [τ, kvOpStep, KVState.commit]
    split <;> simp [KVState.rev, Nat.add_assoc]
  have hlog : τ.log = commitLog σ.log (delChanges (stateAfter σ.log) o) := by
    simp only [τ, kvOpStep, kvLogOk_kvs σ hok, commitLog]
    split
    · rename_i he
      rw [he, KVState.commit_nil]
    · rename_i he
      exact commit_log σ _ he
  have ha : ∀ v ∈ underPfx [] (stateAfter τ.log), v.key ≠ key := by
    rw [hlog, stateAfter_commit_delete]
    intro v hv
    have hv' := (mem_underPfx.mp hv).1
    have hk : o.key = key := rfl
    have he : o.base.rangeEnd = [] := rfl
    simp [applyTxnOp, inRange, hk, he] at hv'
    exact hv'.2
  subst r
  iintro #Hpost
  ihave ⟨#Hreach, -⟩ := km_reached_of γ τ.changes τ.rev (Nat.le_of_eq (kvLogOk_rev τ hpost))
    (by have := h63.lt; omega) $$ Hpost
  ihave ⟨#Hstate, -⟩ := km_etcdState_last γ τ [] hpost $$ Hpost
  iframe Hreach
  unfold etcdAbsent
  iexists underPfx [] (stateAfter τ.log)
  rw [etcdModelOfKV_etcdState]
  iframe Hstate
  ipureintro; exact ha

/-- What the header identifies in the history and the original delete contract. -/
def unlockResult (γ : KMNames) (key : GoString) (m : HdrM) : IProp GF :=
  iprop(deleteResult (EM := etcdModelOfKV γ) [] (W64 0) (opDeleteModel key []) GoInterface.nil ∗
    etcdReached (EM := etcdModelOfKV γ) m.revision ∗
    etcdAbsent (EM := etcdModelOfKV γ) [] key m.revision)

instance unlockResult_persistent (γ : KMNames) (key : GoString) (m : HdrM) :
    Persistent (unlockResult (GF := GF) γ key m) := by
  unfold unlockResult
  infer_instance

/-- A successful Unlock returns a revision at least as high as any previously
observed revision supplied by its caller, including on a no-op deletion. -/
def unlockAfter (γ : KMNames) (key : GoString) (lo : w64) (m : HdrM) : IProp GF :=
  iprop(⌜sint.Z lo ≤ sint.Z m.revision⌝ ∗ unlockResult γ key m)

open mvcc txn in
omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
private theorem unlock_floor (key : GoString) (σ : KVState) (r lo : w64)
    (hle : sint.Z lo ≤ σ.rev) (h63 : kvRevFits (σ.rev + 1))
    (hr : r = W64 ((kvOpStep (.deleteRange (deleteWireOf (opDeleteModel key []))) σ).rev : Int)) :
    sint.Z lo ≤ sint.Z r := by
  have h := h63.lt
  rw [hr]
  simp only [kvOpStep, KVState.commit]
  split <;> simp only [KVState.rev, List.length_append, List.length_cons, List.length_nil] at *
    <;> word

variable [HasExt reflectExt]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

/-- The delete with this context and key. No option, so no panic and a one-key range. -/
theorem unlockDeleteAt_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (api : Loc) (γ : KMNames) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (key : GoString) (hsize : key.length ≤ 2 ^ 28)
    (hkeep : unlockPreserves γ key)
    (lo : w64) (hpos : 1 ≤ sint.Z lo) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      kmInv γ ∗ kmReachedAt γ lo ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ⊢
      unlockDeleteAt (kvIfaceOf api) ctx key (unlockAfter γ key lo) := by
  iintro ⟨#Pc, #Hkv, #Hinv, #H1, #Hctx, #Hmd⟩
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  iunfold ctxErrClientAllW at Hall
  ihave #Hce := Hall $$ %ctx %cs Hctx
  ihave #Hok := ctxOk_of_isContext ctx cs $$ [$Hctx $Hmd]
  iunfold kmReachedAt at H1
  icases H1 with ⟨%L, #HL, %H1l⟩
  have h1 : 1 ≤ L.length := by omega
  have hlo : sint.Z (W64 0) ≤ L.length := by
    have hz : sint.Z (W64 0) = 0 := by decide
    omega
  have hu : KeyRangeUnder [] (opDeleteModel key []).key (opDeleteModel key []).base.rangeEnd :=
    keyRangeUnder_key [] key List.nil_prefix
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  ihave #Hopts := optsAt_nil (GF := GF)
  unfold unlockDeleteAt
  iintro !> %Φ !> Hlt HΦ
  ihave Hau := km_write_au γ L (.deleteRange (deleteWireOf (opDeleteModel key [])))
    hkeep $$ [$Hinv $HL]
  iunfold kvOpAu1 at Hau
  iunfold kvAu1 at Hau
  iapply (v3.kv.wp_Delete api γ.kv none false ctx cs key slice.nil []
    (kmWriteQ γ L (.deleteRange (deleteWireOf (opDeleteModel key []))))) $$ [Hlt Hau]
  · iframe Hlt Pc HkvW Hok Hce Hopts
    isplitl []
    · ipureintro; exact ⟨deleteOp_not_panics key, rfl, KVOp.inWO_none _⟩
    isplitl [Hau]
    · iexact Hau
    ipureintro; exact deleteOp_size hsize
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, #Hmsg, HQ, %Hs⟩ | ⟨%Herr, -⟩)
  · subst Herr
    obtain ⟨-, -, hr, h63, hok, hpost⟩ := Hs
    iunfold delRespMsg at Hmsg
    icases Hmsg with ⟨-, %hdr, %sl, %ps, #Hhdr, #Hfull, -⟩
    iright
    isplitr
    · ipureintro; rfl
    iexists hdr, m.hdr
    iframe Hhdr Hfull
    unfold unlockAfter unlockResult
    iunfold kmWriteQ at HQ
    icases HQ with ⟨#Hpost, #Hpre, %hp, Htok⟩
    isplitr
    · ipureintro
      exact unlock_floor key σ m.hdr.revision lo
        (by have := hp.length_le; have := kvLogOk_rev σ hok; omega) h63 hr
    isplitl [Htok]
    · iapply (deleteResult_of_km γ [] (W64 0) _ hu L hlo h1 σ hok h63 hpost)
      iunfold kmWriteQ
      iframe Hpost Hpre Htok
      ipureintro; exact hp
    iapply (unlockHeader_of_km γ key σ m.hdr.revision hok h63 hpost hr) $$ Hpost
  · ileft
    ipureintro; exact Herr.1

variable [HasExt idIssueExt] [HasExt netExt] [π : NetProtoGS]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Unlock over a client returned by New, connected directly to the members with auth off.
The receive limit bounds the forwarded key. The history premise follows from either
`unlockPreserves_of_fence` or `unlockPreserves_of_writable`. -/
theorem LockServer.wp_UnlockNetwork [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (sv : GoInterfaceOk) (c req : Loc)
    (ksl : GoSlice) (key : GoString) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (maxReq : Nat) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (hauth : Γ.auth = false)
    (γ : KMNames) (hγ : γ.kv = Γ.kv) (hkeep : unlockPreserves γ key)
    (lo : w64) (hpos : 1 ≤ sint.Z lo) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock ∗
      levelTok 0 ∗ isLockService sv c ∗ isNewClient c eps V ∗ clientNoProxy c ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kmInv γ ∗ kmReachedAt γ lo ∗
      structFieldRef v3lockpb.UnlockRequest go!"Key" req ↦□ ksl ∗ ksl ↦*□ key ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Unlock" sv.v)) (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3lockpb.UnlockResponse) (m : HdrM),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗ hdrFull hdr m ∗ unlockAfter γ key lo m) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hsv, #Hcl, #Hnp, #Hms, #Hinv, #H1, #Hkf, #Hks, %hsz, #Hctx, #Hmd⟩ HΦ
  iunfold isLockService at Hsv
  icases Hsv with ⟨%ls, %h, #Hls⟩
  obtain ⟨rfl, -⟩ := h
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%api, #Hclient⟩ := kvClient_of_new c eps V Γ $$ [$Hcl $Hnp $Hms]
  ihave #Hs := isKv_of_kvClientAt c api eps V Γ hauth $$ Hclient
  ihave #Hkv : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]; iexact Hs
  iunfold kvClientAt at Hclient
  icases Hclient with ⟨-, -, #HKV, -⟩
  have hl := v3rpc.grpcRecvBytesOk.lt hsz.1 hsz.2
  ihave HDel := unlockDeleteAt_of_km api γ ctx cs key (by omega) hkeep lo hpos
    $$ [$Pc $Hkv $Hinv $H1 $Hctx $Hmd]
  iapply lockServer.Unlock.wp_proofCall ls c req ksl key (kvIfaceOf api) ctx (unlockAfter γ key lo)
    $$ [$Hpkg $Hlt $Hls $HKV $Hkf $Hks $HDel]
  iexact HΦ

end Perennial.EtcdGrove.v3lock
end
