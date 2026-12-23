/- The Lock handler needs a session and a mutex for just the requested name. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer
public import Proof.go_etcd_io.etcd.client.v3.concurrency.SessionStart
public import Proof.fmt.SprintfPure
public import Spec.go_etcd_io.etcd.client.v3.concurrency.WithLease
public import Spec.go_etcd_io.etcd.client.v3.concurrency.WithContext
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Orphan
public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewMutex
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Lock
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Header
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Key

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3lock

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

/-- NewSession starts the session without needing a revocation permit. -/
abbrev startSessionAt : Prop :=
  ∀ (cl : Loc) (cx : GoInterface) (sl : GoSlice) (gs : List (SessionOpts → SessionOpts))
    (pctx : GoInterfaceOk) (pcs : context.ContextDesc (IProp GF)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗
        sessionStartClient cl cx ∗ sessOptsAt sl gs ∗
        ⌜(sessOptsFold gs (SessionOpts.init cx)).ctx = GoInterface.ok pctx⌝ ∗
        context.isContext pctx pcs ∗ metadata.outgoingCtxOkC pctx }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSession)) (Val #cl)) (Val #sl))
    {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗
        (⌜s = null ∧ err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil ∧ s ≠ null⌝ ∗ ∃ (γ : SessionNames) (id : w64),
            isSession s γ cl id ∗ ⌜sessionLeaseOk (sessOptsFold gs (SessionOpts.init cx)) id⌝)) }}

/-- Preserve the initial acquisition and the final check separately. Another caller
can delete and recreate this session key while we wait for earlier keys. -/
def lockReply (name : GoString) (lease : w64) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (key : GoString) (id rev R : w64) (hdr : Loc) (ksl : GoSlice)
          (v : v3lockpb.LockResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Key' = ksl⌝ ∗ ksl ↦* key ∗ hdrRevAt hdr R ∗
        etcdReached R ∗ (lockedAt (name ++ go!"/") key rev R ∨ keyRecreated (name ++ go!"/") key rev R) ∗
        (∃ (tx : Loc) (fresh : Bool), acquisition (name ++ go!"/") key id rev tx fresh) ∗
        ⌜id ≠ W64 0 ∧ (lease ≠ W64 0 → id = lease) ∧ (name ++ go!"/") <+: key ∧
          key = sessionKey (name ++ go!"/") id ∧ key.length ≤ 2 ^ 28 ∧
          0 < sint.Z rev ∧ sint.Z rev ≤ sint.Z R⌝) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝)

theorem lockServer.Lock.wp_proofCall
    (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)]
    (hNS : startSessionAt (GF := GF) (hG := hG))
    (hWL : concurrency.WithLease.spec (GF := GF) (hG := hG))
    (hWC : concurrency.WithContext.spec (GF := GF) (hG := hG))
    (hOr : concurrency.Session.Orphan.spec (GF := GF) (hG := hG))
    (hNM : concurrency.NewMutex.specAt (GF := GF) (hG := hG) C)
    (hML : concurrency.Mutex.Lock.specAt (GF := GF) (hG := hG) C)
    (hMH : concurrency.Mutex.Header.spec (GF := GF) (hG := hG))
    (hMK : concurrency.Mutex.Key.spec (GF := GF) (hG := hG))
    (ls c req : Loc) (cctx : GoInterface) (nsl : GoSlice) (name : GoString) (lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock ∗
      levelTok 0 ∗ isLockServer ls c ∗ sessionStartClient c cctx ∗ C c (name ++ go!"/") ∗
      structFieldRef v3lockpb.LockRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name⌝ ∗
      structFieldRef v3lockpb.LockRequest go!"Lease" req ↦□ lease ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (ls @!! go.GoType.PointerType lockServer.ty @!! go!"Lock"))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      lockReply name lease resp err }} := by
  wp_start as ⟨Hlt, #Hls, #Hsc, #Hmc, #Hnf, #Hns, %Hrecv, #Hlf, #Hctx, #HctxC⟩
  iunfold isLockServer at Hls
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  wp_auto
  wp_apply hWL $$ [$Hcpkg] as %f1 #Hf1
  (try wp_auto)
  wp_apply hWC $$ [$Hcpkg] as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %slp ⟨Hsl, -⟩
  ipersist Hsl
  ihave #Hopts : iprop(sessOptsAt (slice.mk slp (W64 2) (W64 2))
      [withLeaseSM lease, withContextM (GoInterface.ok ctx)]) $$ []
  · iunfold sessOptsAt
    iexists [f1, f2]
    isplit
    · iExactEq Hsl; rfl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hfi %Hgi
    rcases i with _ | _ | i
    · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf1
    · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf2
    · simp at Hfi
  (try wp_auto)
  wp_apply hNS c cctx _ [withLeaseSM lease, withContextM (GoInterface.ok ctx)] ctx cs $$
      [$Hcpkg $Hlt $Hsc $Hctx $HctxC] as %s %err ⟨Hlt, Hs⟩
  · isplitr
    · iExactEq Hopts; rfl
    ipureintro; rfl
  icases Hs with (%Hs | ⟨%Hs, %γ, %id, #Hss, %Hid⟩)
  · obtain ⟨rfl, Herr⟩ := Hs
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      unfold lockReply
      iright
      ipureintro
      exact ⟨rfl, Herr⟩
  obtain ⟨rfl, Hsn⟩ := Hs
  (try wp_auto)
  wp_apply hOr s γ c id $$ [$Hcpkg $Hss] as -
  (try wp_auto)
  wp_apply wp_bytes_to_string nsl name DFrac.discard $$ [$Hns] as -
  (try wp_auto)
  wp_apply hNM s γ c id name $$ [$Hcpkg $Hss $Hmc] as %m ⟨#Hm, Hmst⟩
  · ipureintro; exact v3rpc.grpcRecvBytesOk.lt Hrecv.1 Hrecv.2
  (try wp_auto)
  ihave #Hlo := etcdReached_zero (GF := GF)
  wp_apply hML m s γ c id (name ++ go!"/") MutexSt.init ctx cs (W64 0) $$
      [$Hcpkg $Hlt $Hm $Hmst $Hctx $HctxC $Hlo] as %err ⟨Hlt, Hl⟩
  icases Hl with (⟨%Herr, %key, %rev, %R, %hdr, Hmst, #Hhr, #HR, Hlk, Hacq, %Hpk⟩ |
    ⟨#Hpe, %st', %R, Hmst, -, -, -⟩ | ⟨%Hne, %st', Hmst⟩)
  · subst Herr
    (try wp_auto)
    wp_apply hMH m ⟨key, rev, hdr⟩ $$ [$Hcpkg $Hmst] as Hmst
    (try wp_auto)
    wp_apply hMK m ⟨key, rev, hdr⟩ $$ [$Hcpkg $Hmst] as Hmst
    (try wp_auto)
    wp_apply wp_string_to_bytes key as %ksl ⟨Hksl, -⟩
    (try wp_auto)
    irename «$r0» => Hr
    generalize «$r0_ptr» = r at *
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    unfold lockReply
    ileft
    isplitr
    · ipureintro; rfl
    iexists key, id, rev, R, hdr, ksl, _
    iframe Hr Hksl Hhr HR Hlk
    icases Hacq with ⟨%tx, %fresh, Hacq⟩
    iunfold acquisition at Hacq
    icases Hacq with ⟨%Hkey, #Htx, Hstate⟩
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Hstate]
    · iexists tx, fresh
      unfold acquisition
      iframe Htx Hstate
      ipureintro; exact Hkey
    ipureintro
    refine ⟨Hid.1, Hid.2, Hpk.1, Hkey, ?_, Hpk.2.2⟩
    have := fmt.length_hexPad_zero_le (sint.Z id) (by word)
    have := v3rpc.grpcRecvBytesOk.lt Hrecv.1 Hrecv.2
    have hslash : (go!"/").length = 1 := by decide
    rw [Hkey, sessionKey, List.length_append, List.length_append]
    omega
  · iunfold isPkgErr at Hpe
    icases Hpe with ⟨-, %Hne⟩
    cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      unfold lockReply
      iright
      ipureintro
      exact ⟨rfl, Hne⟩
  · cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      unfold lockReply
      iright
      ipureintro
      exact ⟨rfl, Hne⟩

end proof

end v3lock
end EtcdGrove
end Perennial
