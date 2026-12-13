/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean` (#90 lease timing, R2, 2026-12-12,
ledger "2026-12-11 R2"): `TimeToLiveHTTP.wp_proof`'s, with the `LeaseKeepAliveRequest`/`Response` codecs. The
request marshalled (`proto.MarshalPb.spec`, frozen first), built (`http.NewRequest` of the literal URL, (U)),
given its context and header, sent by `leasehttp`'s client (`ClientDo.spec`) with a fresh ticket registered at the
send time (`renew_ticket_alloc`; `renewProtoOk`'s request law), its reply read and, on a `200`, decoded
(`renewProtoOk`'s decodability law) and turned into the promise (its promise law at the registered `oτ0`).
It replaced the axiom `RenewHTTP.wp_proof` (2026-12-12).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewHTTP
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.readResponse
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.bytes.NewReader
public import Spec.fmt.ErrorfPlain
public import Perennial.Spec.fmt.Errorf
public import Perennial.Proof.fmt.BytesResults
public import Proof.fmt.OutLemmas
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.errors.NewVarCell
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.ErrStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The keep-alive request, frozen** (`&pb.LeaseKeepAliveRequest{ID: id}`, its unknown fields nil):
`proto.Marshal`'s argument. -/
theorem leasehttp.kaReq_freeze (l : Loc)
    (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest) (E : CoPset)
    (hU : v.unknownFields' = slice.nil) :
    (l ↦ v : IProp GF) ⊢ |={E}=> EtcdPb.leaseKeepAliveReqRoC l ⟨v.ID', []⟩ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, ID, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imodintro
  unfold EtcdPb.leaseKeepAliveReqRoC EtcdPb.leaseKeepAliveReqCells EtcdPb.leaseKeepAliveReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexact ID
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- The keep-alive request: one varint (`proto.Marshal`'s bound). -/
theorem leasehttp.kaReq_size (i : w64) :
    EtcdPb.leaseKeepAliveReqSize ⟨i, []⟩ < 2 ^ 48 := by
  have hv : varintSize (uint.nat i) ≤ 10 := by
    have h1 : uint.nat i < 2 ^ 64 := by unfold uint.nat; word
    have := varintSize_le_of_lt128 9 (uint.nat i) (Nat.lt_of_lt_of_le h1 (by decide))
    omega
  unfold EtcdPb.leaseKeepAliveReqSize
  simp only [List.length_nil]
  split <;> omega

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

theorem leasehttp.RenewHTTP.wp_proof
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hKAq : PbCodecOk (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)))
    (hKAp : PbCodecOk (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)))
    (hNR : bytes.NewReader.spec (GF := GF) (hG := hG))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hSet : http.HeaderSetPtr_spec (GF := GF))
    (hWithContext : http.WithContext_spec (GF := GF))
    (hDo : leasehttp.ClientDo.spec (GF := GF) (hG := hG))
    (hRR : leasehttp.readResponse.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfPlain.spec (GF := GF) (hG := hG))
    (hErrorfB : _root_.Perennial.fmt.Errorf.spec_bytes (GF := GF) (hG := hG)) :
    leasehttp.RenewHTTP.spec (GF := GF) (hG := hG) := by
  intro ctx cd id url host rt P γr K rp oτ0 nf gw og hurl hhost hog hlaw
  obtain ⟨hlStr, hlReq, hlProm, hlDec, hl404⟩ := hlaw
  wp_start as ⟨#Hde, #Hnc, #Hcc, #Hrt, #Hpa, #Hreg, HK, #Hgw⟩
  wp_auto
  wp_apply wp_alloc as %lq Hlq
  -- `proto.Marshal(&pb.LeaseKeepAliveRequest{ID: int64(id)})`: the request frozen
  imod leasehttp.kaReq_freeze _ _ ⊤ rfl $$ Hlq with #Hro
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  have hM := hMar EtcdPb.pbLeaseKeepAliveReqC hKAq lq ⟨id, []⟩ trivial (leasehttp.kaReq_size id)
  simp only [EtcdPb.pbLeaseKeepAliveReqC_ty, EtcdPb.pbLeaseKeepAliveReqC_roC] at hM
  wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
  · iframe #
  try wp_auto
  try wp_func_lits
  try wp_auto
  -- the client: `clientAt`, its `CheckRedirect` etcd's (`redirLastOk`)
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hhi := net.http.httpInit_access $$ Phttp
  iunfold net.http.httpInit at Hhi
  iunfold EtcdGrove.errorsNewVar at Hhi
  icases Hhi with ⟨%xu, #Hxu, -⟩
  ipersist «$r0»
  ihave #Hcl : (∃ cr, http.clientAt «$r0_ptr» rt (W64 0) cr ∗ http.redirLastOk cr : IProp GF) $$ []
  · iexists _
    isplitl
    · iunfold http.clientAt
      rw [show (W64 0 : w64) = 0 from rfl,
        show (zero_val _root_.Perennial.net.http.CookieJar : GoInterface) = GoInterface.nil from rfl]
      iexact «$r0»
    · iunfold http.redirLastOk
      imodintro
      iintro %r %via %Φr HΦr
      wp_auto
      iapply HΦr
      iexact Hxu
  icases Hcl with ⟨%cr, #Hcli, #Hredir⟩
  -- `http.NewRequest("POST", url, bytes.NewReader(lreq))`, the literal URL of an unreserved path ((U))
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  wp_apply hNR d _ (DFrac.own 1) $$ [Hd] as %lr Hlr
  · iframe #; iexact Hd
  try wp_auto
  wp_apply (hNewRequest go!"POST" url
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Reader.ty) #lr)
      (.fixed (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) host
      go!"/leases" (Or.inr ⟨hurl, by decide⟩) hhost (by decide) (Or.inl rfl))
    $$ [Hlr] as %req ⟨Hreq, Hstr⟩
  · rw [http.bodyHas_fixed]
    unfold http.readerHas
    iright; iright
    iexists lr
    iframe Hlr
    ipureintro; rfl
  try wp_auto
  -- `req = req.WithContext(ctx)`
  wp_apply hWithContext req _ (.fixed _) ctx $$ [$Hreq $Hstr] as %req' ⟨Hreq, Hstr, #Hrctx⟩
  try wp_auto
  -- `req.Header.Set("Content-Type", "application/protobuf")`
  iunfold http.reqOwn at Hreq
  icases Hreq with ⟨%hm, #Hhf, Hhm, Hrest, %Hcan0⟩
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  try wp_auto
  ihave Hreq : http.reqOwn req' (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) $$ [Hhm Hrest]
  · iunfold http.reqOwn
    iexists hm
    simp only [http.reqRest, http.Body.bytes]
    isplitr
    · iexact Hhf
    isplitl [Hhm]
    · iexact Hhm
    isplitl [Hrest]
    · iexact Hrest
    · ipureintro; exact http.hdrsCanon_hdrSet _ _ _ http.hdrsCanon_nil (by decide)
  -- the package facts: `ErrLeaseNotFound` (its leaf and its message cell), `ErrLeaseHTTPTimeout`'s cell
  ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plz
  icases Hli with ⟨#HNF, -, -, -, -, -, -, #CLNF, -⟩
  ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hlh with ⟨-, -, -, -, #HTO⟩
  -- `cc.Do(req)`: at the network whose every host speaks `P`, with a fresh ticket registered at `oτ0`
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%Hrteq, #Hrtall⟩
  obtain ⟨t, Hrteq⟩ := Hrteq
  subst Hrteq
  ihave #Hrtk := Hrtall $$ %(⟨fun _ => P⟩ : http.HttpNet GF)
  imod (leasehttp.renew_ticket_alloc γr oτ0 og ⊤ (fun _ _ => CoPset.mem_full)) $$ Hreg with ⟨%γk, Htk, #Hrg, #Hrs⟩
  ihave #Hpreq : P.req (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk $$ [HK]
  · iapply hlReq
    iframe Hrg HK Hgw
    ipureintro; intro i hi; rw [hog i hi]; rfl
  wp_apply (hDo ⟨fun _ => P⟩ «$r0_ptr» _
      ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩ cr req' (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩) ctx cd rfl rfl)
    $$ [Hreq Hstr Htk] as %resp %err Hres
  · iframe Hcli Hredir Hrtk Htk
    isplitl [Hreq Hstr]
    · iunfold leasehttp.doReq
      iframe Hreq Hstr Hrctx Hde Hnc Hcc
    isplitr
    · ipureintro; exact hlStr _ _
    isplitr
    · iexact Hpa
    · imodintro; iexact Hpreq
  iunfold leasehttp.doResp at Hres
  icases Hres with (⟨%Herr, #HerrS, #Hte⟩ | ⟨%Hnil, %st, %rd, #Hra, #Hrw, Hrr, #Hrc, #Hre⟩)
  · -- `Do` failed: its error, net/http's
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
      wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact Herr
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  subst Hnil
  wp_auto
  -- `b, err := readResponse(resp)`
  wp_apply (hRR ⟨fun _ => P⟩ resp st rd _ (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk
      (show go!"POST" ≠ go!"HEAD" by decide) (show go!"POST" ≠ go!"CONNECT" by decide)) $$ [Hrr] as %b %rerr Hrres
  · iframe Hra Hrr
  icases Hrres with (⟨%Hrerr, %bs, Hb, %Hblen, #Hw⟩ | ⟨%Hrerr, #HrS, #HrE⟩ |
    ⟨%x, %msg, %Hx, #Hxc, #HxM⟩)
  rotate_left
  · -- the body's read failed: net/http's error
    cases rerr with
    | nil => exact absurd rfl Hrerr
    | ok ei =>
      wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact Hrerr
      ihave #Hte := Hre $$ HrE
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  · -- too long a body: `readResponse`'s own error
    obtain ⟨Hx, Hpfx⟩ := Hx
    subst Hx
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  -- the reply read whole: its status
  subst Hrerr
  iunfold http.respAt at Hra
  icases Hra with ⟨#HSC, -, -, -⟩
  wp_auto
  wp_if_destruct
  · -- `408`: `ErrLeaseHTTPTimeout`
    iunfold EtcdGrove.errVarCell at HTO
    icases HTO with ⟨%xt, #Hxt, #Hxtc⟩
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound xt _ (by decide) $$ CLNF Hxtc
  try wp_auto
  wp_if_destruct
  · -- `404`: the lessor's `ErrLeaseNotFound`
    ihave #Hv : errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound $$ []
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HNF
    ihave ⟨%e, #He, #Hae⟩ := errVarLeaf_get _ $$ Hv
    wp_auto
    iapply HΦ
    iright; ileft
    isplitr
    · ipureintro; exact nofun
    isplitr
    · iexact Hae
    -- (#90 R2, the forwarded `404`) the answer's evidence at the ticket's grant witness (`renewProtoOk`'s fifth law)
    imodintro
    iintro %i %hi
    subst hi
    iapply hl404 host _ γk bs oτ0 i
    iframe Hw Hrg
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- another status: `fmt.Errorf("lease: unknown error(%s)", b)`, `b` a `[]byte` under `%s` (not `string(b)`, as
    -- `TimeToLiveHTTP`): its bytes lent to Perennial's `fmt.Errorf.spec_bytes`; the message is
    -- `lease: unknown error(` ++ the body ++ `)` (`fmt.SprintfOutB.text_s_bytes`), an `*errors.errorString`.
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    have hds : _root_.Perennial.fmt.fmtDirectives go!"lease: unknown error(%s)" =
        some [⟨W8 115, false⟩] := by decide
    have hnw : ∀ d ∈ ([⟨W8 115, false⟩] : List _root_.Perennial.fmt.Directive), d.verb ≠ W8 119 := by
      decide
    wp_apply (hErrorfB (fun _ => some (_root_.Perennial.fmt.Lent.bytes bs)) (DFrac.own 1)
        go!"lease: unknown error(%s)" _ _ (DFrac.own 1)) $$ [Hasl Hb]
      as %err ⟨-, -, %s, %Hs, Herr⟩
    · iframe #; iframe Hasl
      try simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, List.set_cons_succ, List.set_cons_zero]
      isplitl [Hb]
      · unfold _root_.Perennial.fmt.bytesOwn _root_.Perennial.fmt.bytesArgOwn
        isplitl
        · iexists ⟨go.GoType.SliceType go.byte, #b⟩, b
          iframe Hb
          ipureintro; exact ⟨rfl, rfl, rfl⟩
        · iapply BigSepL.bigSepL_nil.2; itrivial
      · unfold _root_.Perennial.fmt.argsOkB
        iright
        iexists [⟨W8 115, false⟩]
        isplitr
        · ipureintro; exact hds
        unfold _root_.Perennial.fmt.argsOkAtB _root_.Perennial.fmt.argOkAtB
        isplitl
        · iright; ipureintro; rfl
        · unfold _root_.Perennial.fmt.argsOkAtB; itrivial
    have hs : s = go!"lease: unknown error(" ++ bs ++ go!")" :=
      _root_.Perennial.fmt.SprintfOutB.text_s_bytes (ii := ⟨go.GoType.SliceType go.byte, #b⟩)
        (by decide) (by decide) rfl rfl Hs
    have hpfx : (go!"lease: unknown error(" : GoString) <+: s := by
      rw [hs]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    iunfold _root_.Perennial.fmt.errorfErr at Herr
    icases Herr with ⟨%-, #HE, Hcase⟩
    simp only [hds, _root_.Perennial.fmt.wrapArgs, fmt.wrapArgsFrom_noW hnw]
    icases Hcase with ⟨%x, %hx, #Hcell⟩
    subst hx
    ihave #Hxc : errStrCell (GF := GF) x s $$ []
    · unfold errStrCell; iexact Hcell
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound x s
      (fun h => by subst h; exact absurd hpfx (by decide)) $$ CLNF Hxc
  -- a `200`: its body decodable (`renewProtoOk`'s fourth law), so `proto.Unmarshal` gives it back
  ihave %Hbody := hlDec host _ γk bs $$ Hw
  obtain ⟨c, hbs, hufv⟩ := Hbody
  have hcv : (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)).data.ufValid c :=
    (EtcdPb.pbLeaseKeepAliveRespC_ufValid c).2 hufv
  ihave ⟨%Hpos, Hprom⟩ := hlProm host _ γk oτ0 c hufv $$ [Hw Hrs]
  · rw [← hbs]; iframe Hw Hrs
  have hU := hUnm EtcdPb.pbLeaseKeepAliveRespC hKAp b bs (DFrac.own 1) «$r0_ptr»
  simp only [EtcdPb.pbLeaseKeepAliveRespC_ty, EtcdPb.pbLeaseKeepAliveRespC_blank] at hU
  wp_apply hU $$ [$Hb $«$r0»] as %uerr ⟨-, %Hun, Hdec⟩
  have huerr : uerr = GoInterface.nil := Hun ⟨c, trivial, hcv, hbs⟩
  subst huerr
  ihave ⟨%c', Hc, %Hc'⟩ := Hdec $$ %rfl
  have hc' : c' = c := Hc'.2.2.2 c trivial hcv hbs
  subst c'
  try wp_auto
  -- `lresp.ID`, `lresp.TTL`: the decoded response's
  iunfold EtcdPb.leaseKeepAliveRespOwnC at Hc
  iunfold EtcdPb.leaseKeepAliveRespOwnP at Hc
  icases Hc with ⟨%sc, %ph, %rv, Hq, %Hqv, -, -⟩
  obtain ⟨_, Hid, Httl, _, _⟩ := Hqv
  iStructNamed Hq
  try wp_auto
  wp_if_destruct
  · -- its `ID` is `id`: the reply, with the promise
    try wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rw [Httl]; exact Hpos
    iintro %τ0 %hτ
    ihave Hp := Hprom $$ %τ0 %hτ
    rw [Httl, Hid]
    iexact Hp
  · -- another `ID`: `fmt.Errorf("lease: renew id mismatch")`
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    wp_apply hErrorf _ slice.nil [] (DFrac.own 1) (by refine ⟨_, rfl, ?_⟩; decide) $$ []
      as %x ⟨-, %msg, #Hxc, %Hpfx, #HxM⟩
    · iframe #
      isplitr
      · iapply ownSlice_nil
      fmt_args_intro
      try itrivial
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc

end proof

end EtcdGrove
end Perennial
