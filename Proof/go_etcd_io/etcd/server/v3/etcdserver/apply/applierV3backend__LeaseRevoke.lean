/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart). (Strict M1, 2026-11-05: over
the lessor's `revokeClause`, `lessor.Revoke.spec`'s shape, its one update built by the server's
builders, `envAus`, for a live lease only: otherwise the writer's half is kept, decided by the
coordinator, 2026-11-06; `notes/mvcc-migration/server.md`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeCall

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__LeaseRevoke
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- The backend's post of a KV method (`kvPost` at the chain `backend`: no chain resources, the
trivial classes). -/
theorem apply.kvPost_backend {E : apply.AEnv GF} {a : GoInterface}
    {info : go_etcd_io.etcd.server.v3.auth.AuthInfo} {rq : apply.IRRModel} {log : mvcc.Log}
    {R : apply.Outcome → IProp GF} {Pre Post : IProp GF} {N : apply.Outcome → Prop} :
    (∃ oc : apply.Outcome, ⌜apply.chainStep apply.backendStep .backend rq log oc⌝ ∗ R oc ∗
      apply.kvOwn E (oc.logAfter log) ∗ apply.chainRes .backend a info ∗
      (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ N oc⌝))) ⊢
      apply.kvPost E .backend a info rq log R Pre Post N := by
  iintro ⟨%oc, %H, HR, Hkv, Hres, HPP⟩
  unfold apply.kvPost
  iexists oc
  iframe HR Hkv Hres HPP
  isplitr
  · ipureintro; exact H
  isplitr
  · iapply apply.chainClass_backend
  simp only [apply.chainLeaseClass]; itrivial

/-- **A revocation's lessor-window target** (auth-lease S4 item 7b): the item map after the revocation. -/
theorem apply.revokeWinTgt (w : Option lease.LWin) (rq : apply.IRRModel) (id : w64) (log : mvcc.Log) (T : List w64)
    (h : apply.winTgt w rq log T) (hrq : rq.leaseRevoke = some id) (hk : apply.dispatchKind rq = .leaseRevoke) :
    ∀ (s : Nat) (T' : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64), w = some (s, T') →
      T' = mvcc.leaseItemsOf (mvcc.stateAfter (apply.revokeLog log id)) := by
  intro s T' hw
  have := h s T' hw (.applied (apply.revokeLog log id) false)
    (by unfold apply.backendStep; rw [hk]; exact ⟨id, hrq, rfl⟩)
    (by unfold apply.leaseExactL; rw [hk]; trivial)
  simp only [apply.Outcome.logAfter] at this
  exact this

/-- **A revocation's window drops the lease's items** (item 7b): `revokeClause`'s `winDrops`. -/
theorem apply.revokeWinDrops (w : Option lease.LWin) (rq : apply.IRRModel) (id : w64) (log : mvcc.Log)
    (T : List w64) (h : apply.winTgt w rq log T) (hrq : rq.leaseRevoke = some id)
    (hk : apply.dispatchKind rq = .leaseRevoke) :
    Perennial.EtcdGrove.lease.winDrops w (mvcc.leaseItemsOf (mvcc.stateAfter log))
      (fun it => (mvcc.leaseItemsOf (mvcc.stateAfter log)).lookup it = some id) := by
  intro v hv it hsel _
  obtain ⟨s, T'⟩ := v
  have ht := apply.revokeWinTgt w rq id log T h hrq hk s T' hv
  simp only at ht ⊢
  subst ht
  rw [txn.stateAfter_commitLog]
  change (mvcc.pendItems log ([] ++ (mvcc.leaseDelKeys (mvcc.stateAfter log) id).map mvcc.Change.del)).lookup it = none
  rw [mvcc.pendItems_dels_lookup, if_pos]
  exact (mvcc.leaseDelKeys_mem (mvcc.stateAfter_sorted log) id it.Key').2 hsel

/-- **`a.LeaseRevoke(lc)`** (the lease-revoke plan, 2026-10-31; until then vacuous, D14h): the
lessor's `Revoke` (the contract's clause), then a response with `newHeader()`'s header. -/
abbrev apply.applierV3backend.LeaseRevoke.specClose : Prop :=
  ∀ (E : apply.AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log)
    (T : List w64) (rs : apply.RestM) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendRevokeIs E Ch p ∗
      apply.applyTok E ∗ apply.revokePreClose E Ch .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info r rq id log T rs Pre Q Post }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"LeaseRevoke")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗ apply.kvPost E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info rq log
        (fun o => iprop(apply.revokeOutcomeIs resp err o ∗ apply.revokeResAfter E rq T rs resp err o)) Pre Post
        (apply.revokeNoEff rq T rs) }}

theorem apply.applierV3backend.LeaseRevoke.wp_proofClose
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.LeaseRevoke.specClose (GF := GF) (hG := hG) := by
  intro E Ch p r rq id log T rs Pre Q Post info
  wp_start as ⟨#Hb, Htt, Hpre⟩
  iunfold apply.revokePreClose at Hpre
  icases Hpre with ⟨%Hrq, #Hcp, #Hr, ⟨%c, Hw⟩, Hlive, Hard, Hres, Hrdat, #Hrev, HltT, HRO, %Hmode,
    %B, Hbk, Htk, #Hhk, Htie, HPre, Htr, Hupd⟩
  obtain ⟨Hlm, Hwt⟩ := Hmode
  have Hlgt : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [Hlm]; decide)
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L, #Hknown, Hu, HltL, HWt⟩
  iunfold apply.liveHalf at HltL
  icases HltL with ⟨HltL, Hgate⟩
  ihave %HLT := apply.ltHalf_agree E L T Hlgt $$ [HltL HltT]
  · iframe HltL HltT
  subst HLT
  iunfold lease.lessorUserW at Hu
  icases Hu with ⟨Hown, Hlrd, Hrvk⟩
  iunfold apply.backendRevokeIs at Hb
  icases Hb with ⟨%opts, #Hopts, #Hok, %li, %Hli, #HRv⟩
  ihave #Hb : apply.backendIs E Ch p $$ []
  · iunfold apply.backendIs; iexists opts; iframe Hopts Hok
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨#Hlg, -, -, #Haus, #Hle, -⟩
  iunfold apply.envAus at Haus
  icases Haus with ⟨#HauB, -, #HauE, -, #Hfacts, -⟩
  iunfold apply.leaseRevokeIs at Hr
  icases Hr with ⟨%Hrn, #HrID⟩
  have hstep : apply.backendStep rq log (.applied (apply.revokeLog log id) false) := by
    unfold apply.backendStep; rw [Hrq.2.1]; exact ⟨id, Hrq.1, rfl⟩
  ihave Hnx := apply.certPre_backend_applied E rq log (apply.revokeLog log id) false hstep $$ Hcp
  icases Hnx with ⟨Hnx, HnxT⟩
  -- the writer's facts: its state reachable
  imod Hfacts $$ %log %c Hw with ⟨Hw, -, -, -, %Hreach⟩
  -- ((R-a), 2026-12-08) the contract's hook for `Revoke`; its closing wand runs inside the end update, on the hook's
  -- `Q`, after the commit, with `Post` beside the writer's half
  iunfold apply.revokeUpdate at Hupd
  iunfold apply.domainPlan at Hupd
  icases Hupd $$ Hgate with ⟨%D,%X,Hd,Hupd,Hjoin⟩
  ihave #HRv := HRv $$ %D
  ihave Hrvk : lease.domainIn D (mvcc.api.mvccLeases E.γ) L (L.filter (· != id)) (id ∈ L) $$ [Hrvk Hd]
  · iunfold lease.domainIn; iframe Hrvk Hd
  -- the revocation's update, for a live lease only: the deleter's begin, its payload the end of
  -- the lease's deletions; otherwise the writer's half kept
  ihave Hau2 : (if decide (id ∈ L) then srvApi.auBegin E.γ (srvApi.stAt log c)
      iprop(Perennial.EtcdGrove.lease.winWit (mvcc.api.mvccLeases E.γ) E.win (mvcc.leaseItemsOf (mvcc.stateAfter
          (mvcc.commitLog (srvApi.stAt log c).log (mvcc.leaseDels (mvcc.stateAfter (srvApi.stAt log c).log) id)))) -∗
        Q -∗ srvApi.auEnd E.γ (srvApi.stAt log c)
        (mvcc.leaseDels (mvcc.stateAfter (srvApi.stAt log c).log) id)
        (apply.revokeClose E B (u64Le id).reverse (E.Pk B)
          iprop((srvApi.wStQ E.γs E.stq (apply.revokeLog log id) c ∗ E.Wt E.win) ∗ X)))
        else iprop(True)) ∗
      (if decide (id ∈ L) then iprop(True) else iprop(srvApi.wStQ E.γs E.stq log c ∗ E.Wt E.win))
      $$ [Hw Hnx HnxT HWt Hupd]
  · by_cases hid : id ∈ L
    · simp only [hid, decide_true, ↓reduceIte]
      isplitl
      · iapply HauB $$ %log %c %_ Hw
        iintro Hw
        rw [show (srvApi.stAt log c).log = log from rfl]
        iintro #Hwit HQ
        icases Hupd $$ %trivial HQ with ⟨%x, Hx, Hcl⟩
        ihave He := HauE $$ %log %c %_ %E.win %x Hw HWt Hx Hnx [HnxT]
          %(fun _ => apply.revokeWinTgt E.win rq id log L Hwt Hrq.1 Hrq.2.1) Hwit
        · iintro -; iexact HnxT
        iapply srvApi.auEnd_wand $$ He
        iintro ⟨Hw, HWt, Ho⟩
        ihave Hcl := Hcl $$ Ho
        iunfold apply.revokeClose at Hcl
        iunfold apply.revokeClose
        iintro %v Hv
        imod Hcl $$ %v Hv with ⟨HP, HPost, Hv⟩
        imodintro
        simp only [apply.leaseKey]
        iframe HP HPost Hw HWt Hv
      itrivial
    · simp only [hid, decide_false, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · itrivial
      iframe Hw HWt
  icases Hau2 with ⟨Hau, Hwr⟩
  have hsl : (srvApi.stAt log c).log = log := rfl
  ihave Hown : lease.leaseOwnW (mvcc.api.mvccLeases E.γ) L
      (mvcc.leaseItemsOf (mvcc.stateAfter (srvApi.stAt log c).log)) E.win $$ [Hown]
  · rw [hsl]; iexact Hown
  ihave #Hknown0 : txn.leasesKnown L (mvcc.stateAfter (srvApi.stAt log c).log) $$ []
  · rw [hsl]; iexact Hknown
  iStructNamed Hopts
  wp_auto
  rw [Hli]
  wp_auto
  iunfold apply.revokeClause at HRv
  iunfold apply.rdHeld at Hrdat
  iunfold apply.applyTok at Htt
  icases Htt with Hmr
  -- (D67 step 3b, the chain) the contract's lent read is the storage's (`storageBL_etcd`)
  rw [show apply.bkRd B = mvcc.api.storageBL (mvcc.api.etcdStorage B) from (mvcc.api.storageBL_etcd B).symm]
  wp_apply HRv $$ %id %(srvApi.stAt log c) %L %rs %(1 : Qp).half %B %Pre %Q
      %iprop((srvApi.wStQ E.γs E.stq (apply.revokeLog log id) c ∗ E.Wt E.win) ∗ X) %E.win
      [$Hmr $Hrdat $Hrev $Hbk $Hhk $Htie $HPre $Htr $Hau $Hown $Hrvk $Hknown0 $HRO]
    as %err ⟨Hmr, Hrdat, Hbk, Htie, #Herr, Hcase⟩
  · ipureintro
    exact ⟨⟨rfl, Hrq.2.2.2, Hreach⟩, apply.revokeWinDrops E.win rq id log L Hwt Hrq.1 Hrq.2.1⟩
  ihave Htt : apply.applyTok E $$ [Hmr]
  · iunfold apply.applyTok; iframe Hmr
  icases Hcase with
    (⟨⟨%Hnf, %Hnd⟩, ⟨%e, #He, %Hee⟩, HPre, Hown, Hrvk, -, HRO⟩ |
     ⟨%Hok, ⟨Hw, HPost⟩, Hown, Hrvk, #Hknown', HRO⟩)
  · -- not live: the error, nothing changed (the live set's filter the identity)
    -- the writer's half, kept: no update was taken for a lease not live
    iunfold lease.domainOut at Hrvk
    icases Hrvk with ⟨Hrvk,Hd⟩
    icases Hjoin $$ Hd with ⟨Hgate,-⟩
    isimp only [ite_eq_right Hnf] at Hgate
    ihave Hw2 : iprop(srvApi.wStQ E.γs E.stq log c ∗ E.Wt E.win) $$ [Hwr]
    · simp only [Hnf, decide_false, Bool.false_eq_true, ↓reduceIte]
      iexact Hwr
    icases Hw2 with ⟨Hw, HWt⟩
    have hlog : apply.revokeLog log id = log := by
      try simp only [srvApi.stAt] at Hnd
      unfold apply.revokeLog; rw [Hnd]; rfl
    have hflt : L.filter (· != id) = L :=
      List.filter_eq_self.2 (fun a ha => by
        have : a ≠ id := fun h => Hnf (h ▸ ha)
        simpa using this)
    (try wp_auto)
    iapply wp_fupd
    wp_apply (hHdr E Ch p log c) $$ [$Hb $Htt $Hw]
      as %h ⟨Htt, Hw, %Hh, Hhf, Hrv, Hnxh, Hlbh, %Hlen, #Hhpb⟩
    icases (typedPointsto_not_null_dup _ _ _) $$ «$r0» with ⟨Hr0, %Hnn⟩
    iStructNamed Hr0
    -- (#81 R-W D7 extended) the reply, returned with the error, as the live arm's
    ipersist Header
    ipersist Hrv
    ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.LeaseRevokeResponse _ _ _ _ [] _ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hu] with #Hrpb
    · iframe
    imodintro
    iapply HΦ
    iframe Htt
    iapply apply.kvPost_backend
    iexists (.applied (apply.revokeLog log id) false)
    isplitr
    · ipureintro; exact hstep
    simp only [apply.revokeOutcomeIs, apply.Outcome.logAfter]
    rw [hlog]
    isplitl [Hhf Hnxh Hlbh Hrdat HltT HRO]
    · isplitr
      · isplitr
        · ipureintro; exact Hnn
        iframe Herr
        iunfold apply.revokeErrIs
        iright; iexists e; iframe He; ipureintro; exact Hee
      iunfold apply.revokeResAfter
      rw [apply.revokeIds_applied rq id _ _ L Hrq.2.1 Hrq.1, hflt,
        apply.revokeRest_applied L rq id _ _ rs Hrq.2.1 Hrq.1, if_neg Hnf]
      iframe Hrev HltT HRO
      isplitl [Hrdat]
      · iunfold apply.rdHeld; iexact Hrdat
      -- (#81 R-W D7 extended) the answer: the reply with `newHeader`'s header at the log as it is
      iunfold apply.revokeAnswer
      rw [Hrq.1]
      iexists _
      isplitr
      · ipureintro; rfl
      iright
      isplitr
      · ipureintro; rw [Hee]; intro h; cases h
      iright
      iunfold apply.revokeRespIs
      isplitr
      · ipureintro; exact Hnn
      isplitl [Hhf Hnxh Hlbh]
      rotate_left
      · iexact Hrpb
      iexists log
      iunfold apply.grantHdr
      isplitl [Hhf]
      · iunfold txn.respHdrOwn
        iexists h
        iframe Header
        isplitr
        · ipureintro; exact Hh
        iunfold apply.hdrFields at Hhf
        iexact Hhf
      iexists h, _
      iframe Header Hrv Hnxh Hlbh Hhpb
      ipureintro
      refine ⟨?_, Hlen.1, Hlen.2⟩
      word
    isplitr [HPre]
    · iapply (apply.kvOwn_of_split E log B c)
      iframe Hw Htie
      iunfold apply.kvRest
      iframe Hbk Htk Hhk Hard
      iunfold apply.leasesLive
      iexists L
      iunfold apply.liveHalf; iframe Hknown HltL Hgate HWt
      iunfold lease.lessorUserW
      simp only [srvApi.stAt]
      iframe
    isplitr
    · simp only [apply.chainRes]; itrivial
    iright; iframe HPre; ipureintro
    refine ⟨by first | rfl | exact hlog, ?_, ?_⟩
    · rw [apply.revokeIds_applied rq id _ _ _ Hrq.2.1 Hrq.1, hflt]
    · rw [apply.revokeRest_applied _ rq id _ _ rs Hrq.2.1 Hrq.1, if_neg Hnf]
  · -- live: the lease's keys deleted, the lease gone from both halves of the live set
    simp only [srvApi.stAt] at *
    iunfold lease.domainOut at Hrvk
    icases Hrvk with ⟨Hrvk,Hd⟩
    icases Hjoin $$ Hd with ⟨Hgate,Hpost⟩
    isimp only [ite_eq_left Hok.1] at Hgate
    ihave HPost := Hpost $$ HPost
    imod apply.ltHalf_update E L L (L.filter (· != id)) $$ HltL HltT with ⟨HltL, HltT⟩
    icases Hw with ⟨Hw, HWt⟩
    (try wp_auto)
    iapply wp_fupd
    wp_apply (hHdr E Ch p (apply.revokeLog log id) c) $$ [$Hb $Htt $Hw]
      as %h ⟨Htt, Hw, %Hh, Hhf, Hrv, Hnxh, Hlbh, %Hlen, #Hhpb⟩
    icases (typedPointsto_not_null_dup _ _ _) $$ «$r0» with ⟨Hr0, %Hnn⟩
    iStructNamed Hr0
    ipersist Header
    ipersist Hrv
    -- the literal's hidden cells into protobuf's invariant (#81 R-W D7)
    ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.LeaseRevokeResponse _ _ _ _ [] _ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hu] with #Hrpb
    · iframe
    iapply HΦ
    iframe Htt
    iapply apply.kvPost_backend
    iexists (.applied (apply.revokeLog log id) false)
    isplitr
    · ipureintro; exact hstep
    simp only [apply.revokeOutcomeIs, apply.Outcome.logAfter]
    isplitl [Hhf Hnxh Hlbh Hrdat HltT HRO]
    · isplitr
      · isplitr
        · ipureintro; exact Hnn
        iframe Herr
        iunfold apply.revokeErrIs
        ileft; ipureintro; exact Hok.2
      iunfold apply.revokeResAfter
      rw [apply.revokeIds_applied rq id _ _ L Hrq.2.1 Hrq.1,
        apply.revokeRest_applied L rq id _ _ rs Hrq.2.1 Hrq.1, if_pos Hok.1]
      iframe Hrev HltT HRO
      isplitl [Hrdat]
      · iunfold apply.rdHeld; iexact Hrdat
      -- (X6) the answer: the response's header, `newHeader`'s at the log after
      iunfold apply.revokeAnswer
      rw [Hrq.1]
      iexists _
      isplitr
      · ipureintro; rfl
      ileft
      isplitr
      · ipureintro; exact ⟨Hok.2, Hok.1⟩
      iunfold apply.revokeRespIs
      isplitr
      · ipureintro; exact Hnn
      isplitl [Hhf Hnxh Hlbh]
      rotate_left
      · iexact Hrpb
      iexists (apply.revokeLog log id)
      iunfold apply.grantHdr
      isplitl [Hhf]
      · iunfold txn.respHdrOwn
        iexists h
        iframe Header
        isplitr
        · ipureintro; exact Hh
        iunfold apply.hdrFields at Hhf
        iexact Hhf
      iexists h, _
      iframe Header Hrv Hnxh Hlbh Hhpb
      ipureintro
      refine ⟨?_, Hlen.1, Hlen.2⟩
      word
    isplitr [HPost]
    · iapply (apply.kvOwn_of_split E _ B c)
      iframe Hw Htie
      iunfold apply.kvRest
      iframe Hbk Htk Hhk Hard
      iunfold apply.leasesLive
      iexists (L.filter (· != id))
      iunfold apply.liveHalf; iframe Hknown' HltL Hgate HWt
      iunfold lease.lessorUserW
      iframe
    isplitr
    · simp only [apply.chainRes]; itrivial
    ileft; iexact HPost

theorem apply.applierV3backend.LeaseRevoke.wp_proof
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.LeaseRevoke.spec (GF := GF) (hG := hG) := by
  intro E Ch p r rq id log T rs Pre Q Post info
  iintro %Φ ⟨#Hpkg, #Hb, Htt, Hpre⟩ HΦ
  iunfold apply.revokePre at Hpre
  icases Hpre with ⟨%Hrq, #Hcp, #Hr, Hpre, Hrr, %Hwt⟩
  iunfold apply.mPreK at Hpre
  icases Hpre with ⟨Hw, Hlive, Hard, Hres, %B, Hbk, Htk, #Hhk, Htie, Hcs⟩
  iunfold apply.revokeRes at Hrr
  icases Hrr with ⟨Hrdat, #Hrev, HltT, HRO, Htransfer, %Hlm⟩
  obtain ⟨Hlm, hplain⟩ := Hlm
  ihave #Hbr := apply.backendRevokeIs_plain E Ch p hplain $$ Hb
  iapply apply.applierV3backend.LeaseRevoke.wp_proofClose hHdr E Ch p r rq id log T rs Pre Q Post info
    $$ [$Hpkg $Hbr $Htt Hw Hlive Hard Hres Hbk Htk Htie Hcs Hrdat HltT HRO Htransfer] HΦ
  iunfold apply.revokePreClose
  iframe Hcp Hr Hw Hlive Hard Hres Hrdat Hrev HltT HRO
  isplitr
  · ipureintro; exact Hrq
  isplitr
  · ipureintro; exact ⟨Hlm, Hwt⟩
  iexists B
  iframe Hbk Htk Hhk Htie
  iunfold apply.csContractK at Hcs
  icases Hcs with ⟨HPre, Htr, Hupd⟩
  iframe HPre Htr
  iunfold apply.revokeUpdate
  iunfold apply.domainPlan
  iintro Hgate
  icases apply.domainTransfer_open E T (T.filter (· != id)) (id ∈ T) (Or.inr hplain)
    $$ [$Htransfer $Hgate] with ⟨%D,Hd,HbackD⟩
  iexists D,Post
  iframe Hd
  isplitr [HbackD]
  rotate_left
  · iintro Hd; ihave Hgate := HbackD $$ Hd
    iframe Hgate; iintro H; iexact H
  iintro - HQ
  icases Hupd $$ HQ with ⟨%x, Hx, Hcl⟩
  iexists x
  iframe Hx
  iintro Ho
  have hstep : apply.backendStep rq log (.applied (apply.revokeLog log id) false) := by
    unfold apply.backendStep; rw [Hrq.2.1]; exact ⟨id, Hrq.1, rfl⟩
  iunfold apply.revokeClose
  iintro %v Hv
  imod apply.csCloseK_commit (lg := false) (T := []) x _
    ⟨_, by unfold apply.chainStep; exact hstep, trivial, fun h => absurd h (by decide), rfl⟩ $$ Hcl Ho
    with ⟨HP, HPost⟩
  imodintro
  iframe HP HPost
  rw [hplain]
  itrivial

end proof

end EtcdGrove
end Perennial
