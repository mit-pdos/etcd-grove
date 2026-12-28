/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__GetStream.lean` (#101 item 7). `OpGet` (`OpGet.wp_proofRes`), the
stub's call through `retryKVClient.RangeStream` (its triple: `kVClient.RangeStream`'s), then on success
the channel (`chan.wp_make2`, `start_spsc`) and the goroutine (`wp_fork_level0`, `wp_with_defer`, `wp_for`
with the producer's history as long as the receiver's): a chunk is sent with its index on the down queue
(the receiver's token) and `G`'s fact (the stub's stream specification at the chunk's dispatch); at
`io.EOF` (`errors.Is` true of `io.EOF`'s own value) or a stream error `errors.Is` takes for it, nothing;
at another stream error, `ContextError`'s, not nil; the deferred close with the trivial close resource.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__GetStream
public import Spec.go_etcd_io.etcd.client.v3.Op__toRangeRequest
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__RangeStream
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__RangeStream
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes
public import Proof.errors.NewVar

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem kv.GetStream.wp_proof
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_RangeStream : retryKVClient.RangeStream.spec (GF := GF) (hG := hG))
    (wp_stub : kVClient.RangeStream.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_Is : errors.Is.spec (GF := GF) (hG := hG)) :
    kv.GetStream.spec (GF := GF) (hG := hG) := by
  intro api addrs Up Spec G ctx cd key opts_sl opts R
  wp_start as ⟨Hlt, #Hkv, #Hstr, #HG, #Hdesc, #Hctx, #Hce, #Hopts, HR, HUp, %Hp⟩
  obtain ⟨Hnp, Ht, Hsz⟩ := Hp
  iunfold kvObjAt at Hkv
  icases Hkv with ⟨%rkv, %conn, %sl, #Hremote, #Hrkv, #Hconn, #Hcopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, %Hsc⟩
  iunfold retryKVAt at Hrkv
  icases Hrkv with ⟨%kc, #Hkc, #Hstub⟩
  iunfold isEtcdConn at Hconn
  icases Hconn with ⟨%ic, #Hgc, -, -, -, #Hcs⟩
  ihave #Hwc : etcdWatchConn (GF := GF) conn addrs [ic] $$ []
  · unfold etcdWatchConn; iframe #
  ihave #Hctx' := Hctx
  iunfold ctxOk at Hctx'
  icases Hctx' with ⟨-, #Ho⟩
  iunfold metadata.outgoingCtxOkC at Ho
  icases Ho with ⟨%om, #Hom⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hv := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at Hv
  icases Hv with ⟨%x, #Heofp, -⟩
  have hleaf := errorString_errLeaf x
  wp_auto
  wp_apply (OpGet.wp_proofRes wp_NewOp key opts_sl opts R) $$ [$HR] as %opv ⟨#Hat, HR⟩
  · iframe #; ipureintro; exact Hnp
  try wp_auto
  wp_apply wp_toRangeRequest opv (opGetModel key opts) $$ [] as %r ⟨%req, Hr, #Hk, #He, %Hreq⟩
  · iframe #; ipureintro; exact Ht
  obtain ⟨Hreq, Hunk⟩ := Hreq
  try wp_auto
  wp_apply (wp_retry_RangeStream rkv kc (GoInterface.ok ctx) r sl
    iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
      (kvStubAt kc conn ∗ etcdWatchConn conn addrs [ic] ∗
      isGrpcStreamsMd (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) addrs
        go!"/etcdserverpb.KV/RangeStream" (fun _ => Up) Spec ∗
      v3rpc.kvRangeStreamDescOk ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗ sl ↦*□ vs ∗ callOptsOk vs ∗
      ⌜scalarOpts vs⌝ ∗ (v3rpc.pbRangeRequestS (GF := GF)).send r (rangeWireOf (opGetModel key opts)) ∗
      Up 0 (rangeWireOf (opGetModel key opts)) ∗
      ⌜(v3rpc.pbRangeRequestS (GF := GF)).wireLen (rangeWireOf (opGetModel key opts)) < grpcMsgMax⌝))
    (fun cs err => iprop(levelTok 0 ∗
      (v3rpc.pbRangeRequestS (GF := GF)).send r (rangeWireOf (opGetModel key opts)) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
          (Dn : GoString → GrpcMd → Nat → (v3rpc.pbRangeStreamResponse (GF := GF)).M → IProp GF)
          (cd' : context.ContextDesc (IProp GF)),
        cliBidiStreamIs cs γ v3rpc.pbRangeRequestS v3rpc.pbRangeStreamResponse Up
          (fun a md => iprop(⌜a ∈ addrs⌝ ∗ clientAttemptMd conn om md)) Dn cd' clientRes ∗
        upLb (Req := v3rpc.pbRangeRequestS) γ
          ([rangeWireOf (opGetModel key opts)] : List (v3rpc.pbRangeRequestS (GF := GF)).M) ∗
        upClosed (Req := v3rpc.pbRangeRequestS) γ [rangeWireOf (opGetModel key opts)] ∗
        cliRecvTok (Rep := v3rpc.pbRangeStreamResponse) γ [] ∗
        □ (∀ a md, ⌜a ∈ addrs⌝ -∗ clientAttemptMd conn om md -∗ Spec a md γ (Dn a md))) ∨
      (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)))))
    $$ [Hlt Hr HUp] as %cs %err ⟨Hlt, -, Hres⟩
  · iframe #
    isplitl [Hlt Hr HUp]
    · iframe #
      iframe Hlt HUp
      isplitr
      · ipureintro; exact Hsc
      isplitl [Hr]
      · simp only [v3rpc.pbRangeRequestS, pbRangeRequestU]
        iapply (rangeReq_send_sendU r (rangeWireOf (opGetModel key opts)))
        isplitl [Hr]
        rotate_left
        · ipureintro
          show opWireLen _ < grpcMsgMax
          rw [← Hreq]; exact Hsz.range_lt req
        simp only [pbRangeRequest]
        iexists req, (opGetModel key opts).key, (opGetModel key opts).base.rangeEnd
        iframe Hr Hk He
        ipureintro; exact ⟨Hreq.symm, Hunk⟩
      · ipureintro
        simp only [v3rpc.pbRangeRequestS]
        rw [← Hreq]; exact Hsz.range_lt req
    iintro %Φ' !> HP HΦ'
    iapply (wp_stub kc conn addrs [ic] Up Spec ctx cd om r (rangeWireOf (opGetModel key opts)) sl vs)
      $$ HP HΦ'
  icases Hres with (⟨%Herr, %γs, %Dn, %cd', Hcbs, Hulb, -, HRt, #HSpec⟩ | ⟨%Hcs, #Hoe⟩)
  rotate_left
  · -- the stream's opening failed: `ContextError`'s error
    ihave #Hoe' := Hoe
    iunfold cliOpenErr at Hoe'
    icases Hoe' with ⟨%Hne, #Hse, -⟩
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      try wp_auto
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [] as %err' ⟨%Herr', -⟩
      · iframe #; ipureintro; exact fun _ => Hne.2
      try wp_auto
      iapply HΦ
      iframe Hlt HR
      iright
      ipureintro; exact (Herr'.2 (by simp)).1
  subst Herr
  iunfold cliBidiStreamIs at Hcbs
  icases Hcbs with ⟨%ci, %Hci, -, #HRecv, -, -⟩
  subst Hci
  try wp_auto
  wp_apply (chan.wp_make2 (V := go_etcd_io.etcd.client.v3.RangeStreamResponse) (W64 1)) as %ch %γc ⟨#Hch, -, Hoc⟩
  · ipureintro; word
  try isimp only [show ¬ (W64 1 = W64 0) by decide, ↓reduceIte] at Hoc
  imod (start_spsc ch (rangeStreamElem (getStreamF G γs))
    (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) γc) $$ Hch [Hoc]
    with ⟨%γ, #Hspsc, Hprod, Hcons⟩
  · iright; iexact Hoc
  try wp_auto
  ipersist respCh
  ipersist c
  ipersist ctx
  wp_apply wp_fork_level0 $$ [Hprod HRt]
  · iintro Hl0
    try wp_auto
    wp_bind (App (Val wrapDefer) _)
    wp_apply wp_with_defer as %defer defer
    try wp_auto
    ihave HI : iprop(∃ (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M)
        (sent : List go_etcd_io.etcd.client.v3.RangeStreamResponse),
        spscProducer γ sent ∗ cliRecvTok (Rep := v3rpc.pbRangeStreamResponse) γs L ∗ levelTok 0 ∗
        ⌜sent.length = L.length⌝) $$ [Hprod HRt Hl0]
    · iexists [], []
      iframe
      ipureintro; rfl
    wp_for HI
    icases HI with ⟨Hprod, HRt, Hl0, %Hlen⟩
    try wp_auto
    wp_bind (App (Val #(methods ci.ty go!"Recv" ci.v)) _)
    iapply HRecv $$ %L %(levelTok 0) [HRt Hl0]
    · isplitr
      · ipureintro; rfl
      iframe
    iintro !> %resp %err2 ⟨Hl0, Hres2⟩
    icases Hres2 with (⟨%He2, %a, %md, %m, ⟨%Ha, #HMd⟩, -, Hm, HDn, HRt⟩ |
      ⟨%Hnull, #Heof, %Hne, -, -⟩ | ⟨%Hnull, #Hse⟩)
    · -- a chunk: sent with its index on the down queue and `G`'s fact
      subst He2
      ihave #Hsp := HSpec $$ %a %md %Ha HMd
      ihave #HGx := HG $$ %a %md %γs %(Dn a md) %Ha Hsp
      ihave HGm := HGx $$ %L.length %m HDn
      iunfold cliRecvTok at HRt
      icases HRt with ⟨HRv, #Hdlb⟩
      icases v3rpc.rangeStreamRecv_inner resp m $$ Hm with ⟨%pr, %rr, #Hpr, #Hrr, %Hc⟩
      try wp_auto
      wp_apply wp_spsc_send γ ch (rangeStreamElem (getStreamF G γs))
        (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) sent _ $$ [Hprod HGm]
      · iframe Hspsc Hprod
        iunfold rangeStreamElem
        ileft
        isplitr
        · ipureintro; rfl
        iexists rr
        iframe Hrr
        iunfold getStreamF
        iexists m
        isplitr
        · ipureintro; exact Hc
        rw [Int.toNat_natCast, Hlen]
        iframe HGm
        have hconvD : (@monoListLbOwn GF _ (v3rpc.pbRangeStreamResponse (GF := GF)).M _ γs.down (L ++ [m]) :
            IProp GF) ⊢ @monoListLbOwn GF _ EtcdPb.RangeStreamRespC _ γs.down (L ++ [m]) :=
          BIBase.Entails.rfl
        ihave Hdlb' := hconvD $$ Hdlb
        unfold monoListIdxOwn
        iexists (L ++ [m])
        iframe Hdlb'
        ipureintro; exact List.getElem?_concat_length
      iintro Hprod
      try wp_auto
      wp_for_post
      iframe
      iexists (L ++ [m]), _
      iframe Hprod Hl0
      isplitl [HRv]
      · iunfold cliRecvTok
        iframe HRv Hdlb
      ipureintro; simp [Hlen]
    · -- `io.EOF`: the end (`errors.Is` true of `io.EOF`'s own value)
      iunfold eofIs at Heof
      icombine Heof Heofp gives %Heq
      subst Heq
      try wp_auto
      wp_apply wp_Is (· = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)
        (fun _ => False) _ _ (fun tii h => by cases h; exact hleaf.1)
        (_root_.Perennial.errors.treeTyped_pointer _ _ hleaf.1) $$ [] as %b ⟨-, %HbT, -⟩
      · iframe #
        isplitl
        · iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ hleaf.2.1 hleaf.2.2.1
        · ipureintro; rfl
      have hb : b = true := HbT _ rfl hleaf.1 rfl
      subst hb
      try wp_auto
      wp_for_post
      wp_apply wp_spsc_close γ ch (rangeStreamElem (getStreamF G γs))
        (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) sent $$ [Hprod]
      · iframe Hspsc Hprod
      try wp_auto
      iexact Hl0
    · -- a stream error: `errors.Is` takes it for `io.EOF` (the end), or `ContextError`'s, terminal
      ihave #Hse' := Hse
      iunfold cliStreamErr at Hse'
      icases Hse' with ⟨%Hne, #Hso, -, #Hst, -⟩
      ihave HseX := streamErr_tree _ $$ Hst
      icases HseX with ⟨-, #HseT⟩
      ihave ⟨%S, %M, #Ht, %HS⟩ := HseT $$
        %(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)
      cases err2 with
      | nil => exact absurd rfl Hne.1
      | ok ei =>
      try wp_auto
      try rw [if_pos rfl]
      try wp_auto
      wp_apply wp_Is S M (GoInterface.ok ei) _ (fun tii h => by cases h; exact hleaf.1)
        (HS.2 (fun tii h => by cases h; exact hleaf.1)) $$ [] as %b -
      · iframe #; ipureintro; exact HS.1
      cases b
      · -- not `io.EOF`: `ContextError`'s error sent
        ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hso
        try wp_auto
        wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [] as %err' ⟨%Herr', -⟩
        · iframe #; ipureintro; exact fun _ => Hne.2
        try wp_auto
        wp_apply wp_spsc_send γ ch (rangeStreamElem (getStreamF G γs))
          (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) sent _ $$ [Hprod]
        · iframe Hspsc Hprod
          iunfold rangeStreamElem
          iright
          ipureintro; exact (Herr'.2 (by simp)).1
        iintro Hprod
        try wp_auto
        wp_for_post
        wp_apply wp_spsc_close γ ch (rangeStreamElem (getStreamF G γs))
          (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) _ $$ [Hprod]
        · iframe Hspsc Hprod
        try wp_auto
        iexact Hl0
      · -- `errors.Is` true: the end
        try wp_auto
        wp_for_post
        wp_apply wp_spsc_close γ ch (rangeStreamElem (getStreamF G γs))
          (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) sent $$ [Hprod]
        · iframe Hspsc Hprod
        try wp_auto
        iexact Hl0
  try wp_auto
  iapply HΦ
  iframe Hlt HR
  ileft
  isplitr
  · ipureintro; rfl
  iexists γ, γs
  iframe Hspsc Hcons
  iunfold upLb at Hulb
  unfold upAt monoListIdxOwn
  have hconv : (@monoListLbOwn GF _ (v3rpc.pbRangeRequestS (GF := GF)).M _ γs.up
      (@List.cons OpFull (rangeWireOf (opGetModel key opts)) []) : IProp GF) ⊢
      @monoListLbOwn GF _ (v3rpc.pbRangeRequestS (GF := GF)).M _ γs.up
        (@List.cons (v3rpc.pbRangeRequestS (GF := GF)).M (rangeWireOf (opGetModel key opts)) []) :=
    BIBase.Entails.rfl
  ihave Hulb := hconv $$ Hulb
  iexists _
  iframe Hulb
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
