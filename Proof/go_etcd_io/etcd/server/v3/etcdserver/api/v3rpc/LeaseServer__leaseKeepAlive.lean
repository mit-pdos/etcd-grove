module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer__leaseKeepAlive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.isClientCtxErr
public import Perennial.Spec.errors.Is
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveIface
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option hygiene false in
/-- The loop's return of a stream error, logged (`Debug` for a client's context error, else `Warn`
and `streamFailures` counted): the label slice `lbl` (`"receive"` or `"send"`). -/
local macro "ka_log_ret" lbl:term:max : tactic => `(tactic| (
    wp_auto
    wp_bind (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
    iapply HCtx
    · itrivial
    iintro !> -
    wp_auto
    wp_apply +noauto HErr $$ HE as %cerr HE
    wp_auto
    ihave #Hsvk := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hsok
    wp_apply hICE $$ [Hsok] as %bc -
    · iframe #
    wp_if_destruct
    · wp_apply hZE as %f -
      wp_apply wp_slice_literal (l := [f])
      isplitr
      · ipureintro; rfl
      iintro %fs -
      wp_auto
      wp_apply hZW lg _ _ $$ []
      · iframe #
      wp_apply wp_slice_literal (V := GoString) [$lbl, go!"lease-keepalive"]
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_auto
      wp_apply hCV cvF _ [go!"Type", go!"API"] _ _ $$ [Hlsl] as %c ⟨%ci', %Hc, #Hcs, -⟩
      · iframe #; iframe Hlsl; ipureintro
        exact ⟨HcvFl, prometheus.labelValuesOk_two _ _ _ _ (by decide) (by decide)⟩
      subst Hc
      iunfold prometheus.counterSpec at Hcs
      icases Hcs with ⟨#Hcs, -⟩
      wp_apply Hcs
      wp_for_post
      iapply HΦ
      iframe; iframe #
    · wp_apply hZE as %f -
      wp_apply wp_slice_literal (l := [f])
      isplitr
      · ipureintro; rfl
      iintro %fs -
      wp_auto
      wp_apply hZD lg _ _ $$ []
      · iframe #
      wp_for_post
      iapply HΦ
      iframe; iframe #))

/-- The `j`th response `(id, ttl)` of the `j`th request `q` (`q.id = id`): its `Dn`, from the stream's
specification, given a TTL of `0` or the check's verdict. -/
private theorem ka_dn (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → (w64 × w64) → IProp GF) (j : Nat) (q : KaReqM)
    (id ttl : w64) (hid : q.id = id) :
    v3rpc.kaStreamSpec s E γl γk γs tok Dn ∗ upAt (Req := pbLeaseKeepAliveRequest) γs j q ∗
      ((⌜ttl = W64 0⌝ ∗ □ (⌜q.oPg.isSome⌝ -∗ ⌜γk.lm = .revocable⌝ -∗ v3rpc.leaseEndedK γk id)) ∨
       (⌜0 < sint.Z ttl⌝ ∗ leaseCheckFrom (srvTLSId s) E tok q.nb
        (fun info => leaseKeysVerdictFrom E.authMode q.nb info γl q.mb id .write) ∗
        v3rpc.renewPromise γk q.oτ id ttl)) ⊢
      Dn j (id, ttl) := by
  subst hid
  iintro ⟨#Hs, #Hu, Hv⟩
  iunfold v3rpc.kaStreamSpec at Hs
  icases Hs $$ %j %(q.id, ttl) with ⟨-, Hb⟩
  iapply Hb
  iunfold v3rpc.kaDn
  iexists q
  iframe Hu
  isplitr
  · ipureintro; rfl
  iexact Hv

set_option hygiene false in
/-- The response `(req.ID, $t)` sent (its `Dn` in `HDn`): the reply's whole struct, its header frozen
(`Hhdr`), made the model's message by K2 (`pbLeaseKeepAliveResponse_send_intro`), which consumes it, so none
of its cells stays in the frame across `Send`; the loop goes on, or a failed `Send` is logged and returned. -/
local macro "ka_send" t:term:max : tactic => `(tactic| (
    (try wp_auto)
    ihave Hr0 : «$r0_ptr» ↦ (etcdserverpb.LeaseKeepAliveResponse.mk zeroValDef «$v1_ptr» v.ID' $t
        slice.nil (W32 0)) $$ [state Header ID TTL unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hrn0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    imod (pbLeaseKeepAliveResponse_send_intro «$r0_ptr»
      (etcdserverpb.LeaseKeepAliveResponse.mk zeroValDef «$v1_ptr» v.ID' $t slice.nil (W32 0))
      ⟨cid, mid, r', ht, hl, []⟩ rfl) $$ [Hr0 Hhdr] with Hmsg
    · iframe Hr0; iexact Hhdr
    wp_bind (App (Val #(methods si.ty go!"Send" si.v)) (Val #«$r0_ptr»))
    ihave #HSd := HSend $$ %Ld %«$r0_ptr» %(v.ID', $t)
    iapply HSd $$ [Hstt HDn Hmsg]
    · isplitl [Hstt]
      · iexact Hstt
      isplitl [Hmsg]
      · iexact Hmsg
      iexact HDn
    iintro !> %serr Hsr
    icases Hsr with (⟨%Hserr, Hstt⟩ | ⟨%Hne', #Hse', #Hsok, Hstt⟩)
    rotate_left
    · rcases serr with ei | _
      · ka_log_ret go!"send"
      · exact absurd rfl Hne'
    subst Hserr
    (try wp_auto)
    wp_for_post
    iframe
    iexists (L ++ [q]), (Ld ++ [(v.ID', $t)])
    iframe
    ipureintro; simp [Hlen]))

theorem v3rpc.LeaseServer.leaseKeepAlive.wp_proof
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG))
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hICE : v3rpc.isClientCtxErr.spec (GF := GF) (hG := hG))
    (hZD : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hZW : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hCV : prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG)) :
    v3rpc.LeaseServer.leaseKeepAlive.spec (GF := GF) (hG := hG) := by
  intro p s A cid mid E γl γk S' st γs Up Dn ci tok au cd
  wp_start as ⟨#Hls, #HRn, #Hst, #Htk, #Hspec, #HUp, Hrt, Hstt, HS, HR, HE⟩
  ihave #Hls' := Hls
  iunfold v3rpc.leaseServerAt at Hls'
  icases Hls' with ⟨%Hpn, #Hhdr, #Hle, %lg, #Hlg, #Hlgf⟩
  ihave #Hst' := Hst
  iunfold srvStreamIs at Hst'
  icases Hst' with ⟨%si, %Hsi, #HRecv, #HSend, #HCtx, #Hwkk, #Hlibk, -, #Hnetci, #Hcausek⟩
  iunfold v3rpc.raftLeaseRenew at HRn
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨%eNF, #HNF, #HNFe, %HNFl⟩ := v3rpc.leaseNotFoundErr $$ Hlp
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Heof := v3rpc.eofVar_of_init $$ Pio
  iunfold v3rpc.eofVar at Heof
  icases Heof with ⟨%eofE, #HeofG, %HeofL, #HeofM⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Hvars := v3rpc.watchVars_of_init $$ [Pv3]
  · iframe #; iunfold v3rpc.eofVar; iexists eofE; iframe #; ipureintro; exact HeofL
  iunfold v3rpc.watchVars at Hvars
  icases Hvars with ⟨-, #Hwpv⟩
  iunfold v3rpc.watchPkgVars at Hwpv
  icases Hwpv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, #HstreamF, -, -, -, -, -, -, -⟩
  icases HstreamF with ⟨%cvF, #HcvF, %HcvFl⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hctx2 := Hwkk
  iunfold srvCtxWeak at Hctx2
  iNamed Hctx2
  wp_auto
  ihave Hinv : iprop(∃ (L : List KaReqM) (Ld : List (w64 × w64)),
      "Hrt" ∷ srvRecvTok (Req := pbLeaseKeepAliveRequest) γs L ∗
      "Hstt" ∷ srvSendTok (Rep := pbLeaseKeepAliveResponse) γs Ld ∗
      "%Hlen" ∷ ⌜Ld.length = L.length⌝ ∗ "HS" ∷ S' ∗ "HR" ∷ A.revR ∗
      "HE" ∷ levelTok v3rpc.ctxErrLvl) $$ [Hrt Hstt HS HR HE]
  · iexists [], []; iframe; ipureintro; rfl
  wp_for Hinv
  rw [Hsi]
  wp_apply HRecv $$ Hrt as %req %err Hrr
  icases Hrr with (⟨%Herr, %q, Hrq, HUpq, Hrt⟩ | ⟨#Heofi, %Hne, Hrt, #Hcl⟩ |
    ⟨%Hne, #Hse, #Hsok, Hrt, -⟩)
  · -- a request
    subst Herr
    imod (pbLeaseKeepAliveRequest_recv_view req q) $$ Hrq with ⟨%v, Hreq, %Hqv⟩
    wp_apply hIs (· = GoInterface.nil) (fun _ => False) GoInterface.nil (GoInterface.ok eofE)
      (fun tii h => by cases h; exact HeofL.1.1) (by intro ii tii h; cases h) $$ [] as %b ⟨%Hb, -, -⟩
    · iframe #
      isplitl
      · iintro !> %ii %h; cases h
      · ipureintro; rfl
    have hb : b = false := by simpa using Hb (Or.inl rfl)
    subst hb
    wp_auto
    -- `ls.hdr.fill(resp.Header)`
    ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$v1»
    iStructNamed «$v1»
    -- the header's hidden fields frozen now (its unknown fields nil), for its `hdrRoC` after `fill`
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.ResponseHeader «$v1_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpbh
    · iframe
    ihave Hwh : v3rpc.hdrW «$v1_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
    · iunfold v3rpc.hdrW
      isplitr
      · ipureintro; exact Hvn
      iexists _, _, _, _
      iframe
    imod (v3rpc.hdrRev_in ⊤ A.revR «$v1_ptr» _) $$ [Revision HR] with ⟨Hin, Hkeep⟩
    · iframe
    wp_apply (hFill _ s A cid mid «$v1_ptr» _) $$ [Hwh Hin] as ⟨Hfl, %r', Hout⟩
    · iframe; iframe #
    ihave ⟨HR, %dqr, Hrev, -⟩ := v3rpc.hdrRev_out A.revR «$v1_ptr» _ r' $$ [Hkeep Hout]
    · iframe
    -- the header frozen: its filled fields read-only (`hdrRoC_of_frozen`)
    iunfold v3rpc.hdrFilled at Hfl
    icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
    ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Hrev
    ihave #Hhdr : EtcdPb.hdrRoC «$v1_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
    · iapply (EtcdPb.hdrRoC_of_frozen «$v1_ptr» _ rfl)
      isplitr
      · ipureintro; exact Hvn
      unfold EtcdPb.hdrFields
      iframe #
    -- `ls.le.LeaseRenew(stream.Context(), lease.LeaseID(req.ID))`
    (try wp_auto)
    wp_bind (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
    iapply HCtx
    · itrivial
    iintro !> -
    wp_auto
    ihave #HUp' := HUp
    iunfold v3rpc.kaUpOk at HUp'
    ihave #HUq := HUp' $$ HUpq
    iunfold v3rpc.kaUp at HUq
    icases HUq with ⟨#Hnb, #Hmb, #Hτq, #HPgq⟩
    -- (#90 keepAliveOnce, gap (a)) the request's grant witness, at the decoded id
    ihave #HPgv : iprop(□ (⌜q.oPg.isSome⌝ -∗ ⌜γk.lm = .revocable⌝ -∗ grantSeenK γk v.ID')) $$ []
    · rw [← Hqv]; iexact HPgq
    ihave #HRn' := HRn $$ %ci %tok %cd %v.ID' %q.nb %q.mb %q.oτ %q.oPg
    wp_apply HRn' $$ [HS HE] as %ttl %rerr ⟨HS, HE, Hans⟩
    · iframe; iframe #
    (try wp_auto)
    ihave ⟨Hrt, #Hupq⟩ := srvRecvTok_upAt (Req := pbLeaseKeepAliveRequest) γs L q $$ Hrt
    ihave %Hrn0 := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    iunfold v3rpc.renewAns at Hans
    icases Hans with (⟨%He, Hchk, %Hpos, Hprm⟩ | ⟨%Hne, #Hae, Hev⟩)
    · subst He
      wp_apply hIs (· = GoInterface.nil) (fun _ => False) GoInterface.nil (GoInterface.ok eNF)
        (fun tii h => by cases h; exact HNFl.1) (by intro ii tii h; cases h) $$ [] as %b ⟨%Hb, -, -⟩
      · iframe #
        isplitl
        · iintro !> %ii %h; cases h
        · ipureintro; rfl
      have hb : b = false := by simpa using Hb (Or.inl rfl)
      subst hb
      ihave #Hprm' := v3rpc.renewPromise_of γk q.oτ v.ID' ttl $$ Hprm
      ihave HDn : Dn Ld.length (v.ID', ttl) $$ [Hchk]
      · rw [Hlen]
        iapply (ka_dn s E γl γk γs _ Dn L.length q v.ID' ttl Hqv)
        isplitr
        · iexact Hspec
        isplitr
        · iexact Hupq
        iright
        isplitr
        · ipureintro; exact Hpos
        isplitl [Hchk]
        · iexact Hchk
        · iexact Hprm'
      ka_send ttl
    · cases rerr with
      | nil => exact absurd rfl Hne
      | ok ei =>
        icases Hev with (Hev | #Hnl)
        rotate_left
        · -- (#90 keepAliveOnce) `errors.Is(err, ErrLeaseNotFound)` is `false` (`notLeaseNotFound`'s tree)
          iunfold leasehttp.notLeaseNotFound at Hnl
          ihave #Hnm := Hnl $$ %eNF HNF
          iunfold errors.noMatchTree at Hnm
          icases Hnm with ⟨%S, %M, #Htree, %HS, -⟩
          have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
          wp_apply hIs S M _ (GoInterface.ok eNF) hpt HS.2.1 $$ [] as %b ⟨-, -, %Hb⟩
          · iframe #; ipureintro; exact HS.1
          have hb : b = false := by
            cases b
            · rfl
            · exfalso
              obtain ⟨ii, hS, hii⟩ := Hb eNF rfl HNFl.1 Hne rfl
              obtain ⟨hne, hM⟩ := HS.2.2 ii hS
              rcases hii with h | h
              · exact hne h
              · exact hM h
          subst hb
          wp_auto
          wp_apply (v3rpc.togRPCError_plain hTog) $$ [] as %e ⟨-, #Hsve⟩
          · iapply srvErrIs_of_applyErrIs _ Hne $$ Hae
          (try wp_auto)
          wp_for_post
          iapply HΦ
          iframe; iframe #
        ihave #HIsT := applyErrIs_tree _ $$ Hae
        ihave ⟨%S0, %M0, #Ht0, %HS0⟩ := HIsT $$ %(GoInterface.ok eNF)
        wp_apply hIs S0 M0 (GoInterface.ok ei) (GoInterface.ok eNF)
          (fun tii h => by cases h; exact HNFl.1) (HS0.2 (fun tii h => by cases h; exact HNFl.1))
          $$ [] as %b -
        · iframe #; ipureintro; exact HS0.1
        cases b with
        | true =>
          -- (#90 keepAliveOnce) `errors.Is(err, ErrLeaseNotFound)`: for a request with a grant witness and
          -- revocable leases, the lease has ended (auth on, or revoked: `renewAns`'s error arm), design (A),
          -- E #84 7640449379, `/shared/tmp/lease-notfound-q.md`
          ihave #Hend : iprop(□ (⌜q.oPg.isSome⌝ -∗ ⌜γk.lm = .revocable⌝ -∗ v3rpc.leaseEndedK γk v.ID')) $$ [Hev]
          · by_cases h1 : q.oPg.isSome = true
            · by_cases h2 : γk.lm = .revocable
              · ihave #Hor := v3rpc.leaseEndedK_of_au_or_revoked γk v.ID' $$ [Hev]
                · iapply Hev $$ %h1 %h2
                iintro !> %_ %_
                iexact Hor
              · iintro !> %_ %h2'
                exact absurd h2' h2
            · iintro !> %h1' %_
              exact absurd h1' h1
          ihave HDn : Dn Ld.length (v.ID', W64 0) $$ []
          · rw [Hlen]
            iapply (ka_dn s E γl γk γs _ Dn L.length q v.ID' (W64 0) Hqv)
            isplitr
            · iexact Hspec
            isplitr
            · iexact Hupq
            ileft
            isplitr
            · ipureintro; rfl
            · iexact Hend
          ka_send (W64 0)
        | false =>
          wp_auto
          wp_apply (v3rpc.togRPCError_plain hTog) $$ [] as %e ⟨-, #Hsve⟩
          · iapply srvErrIs_of_applyErrIs _ Hne $$ Hae
          (try wp_auto)
          wp_for_post
          iapply HΦ
          iframe; iframe #
  · -- io.EOF
    iunfold eofIs at Heofi
    icombine Heofi HeofG gives %Heq
    subst Heq
    wp_apply hIs (· = GoInterface.ok eofE) (fun _ => False) (GoInterface.ok eofE)
      (GoInterface.ok eofE) (fun tii h => by cases h; exact HeofL.1.1)
      (_root_.Perennial.errors.treeTyped_pointer eofE _ HeofL.1.1) $$ [] as %b ⟨-, %Hb2, -⟩
    · iframe #
      isplitl
      · iapply _root_.Perennial.errors.errorIsTree_leaf eofE _ _ HeofL.1.2.1 HeofL.1.2.2.1
      · ipureintro; rfl
    have hb : b = true := Hb2 _ rfl HeofL.1.1 rfl
    subst hb
    wp_auto
    wp_for_post
    ihave #Hsv0 : go_etcd_io.etcd.cache.v3.srvErrOk (GF := GF) GoInterface.nil $$ []
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
    iapply HΦ
    iframe; iframe #
  · -- another error
    iunfold streamErr at Hse
    icases Hse with ⟨%Hty, #HseT⟩
    ihave ⟨%S, %M, #Ht, %HS⟩ := HseT $$ %(GoInterface.ok eofE)
    wp_apply hIs S M err (GoInterface.ok eofE) (fun tii h => by cases h; exact HeofL.1.1)
      (HS.2 (fun tii h => by cases h; exact HeofL.1.1)) $$ [] as %b -
    · iframe #; ipureintro; exact HS.1
    wp_if_destruct
    rotate_left
    · wp_for_post
      ihave #Hsv0 : go_etcd_io.etcd.cache.v3.srvErrOk (GF := GF) GoInterface.nil $$ []
      · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
      ihave #Hsvk := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hsok
      iapply HΦ
      iframe; iframe #
    rcases err with ei | _
    · ka_log_ret go!"receive"
    · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
